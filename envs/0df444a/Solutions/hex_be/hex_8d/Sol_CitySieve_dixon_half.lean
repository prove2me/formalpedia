-- Prove2me | solution 1 for CitySieve.dixon_half
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T02:32:23.55451+00:00
-- url     : https://prove2.me/submissions/b9abb4f0-0080-45fe-aa6f-9947c8570efa

import Mathlib
import Definitions.hex_b8.hex_62.Def_CitySieve


namespace CitySieve

theorem zmod_one_ne_neg_one {b : ℕ} (hb : 3 ≤ b) : (1 : ZMod b) ≠ -1 := by
  have : Fact (2 < b) := ⟨by omega⟩
  exact (ZMod.neg_one_ne_one).symm

/-- An odd `n` with two distinct prime factors has a square root of `1` other than `±1`. -/
theorem exists_nontrivial_sqrt_one {n : ℕ} [NeZero n] (hn : Odd n) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) :
    ∃ t : ZMod n, t ^ 2 = 1 ∧ t ≠ 1 ∧ t ≠ -1 ∧ (1 : ZMod n) ≠ -1 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  set a := p ^ n.factorization p with ha
  set b := n / a with hb
  have hadvd : a ∣ n := Nat.ordProj_dvd n p
  have hab : a * b = n := Nat.mul_div_cancel' hadvd
  have hcop : Nat.Coprime a b := Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hn0)
  have hbdvd : b ∣ n := ⟨a, by rw [mul_comm]; exact hab.symm⟩
  have hfp : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpn
  have hpa : p ∣ a := dvd_pow_self p (by omega)
  have hqb : q ∣ b := by
    have : q ∣ a * b := hab ▸ hqn
    rcases (Nat.Prime.dvd_mul hq).mp this with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)) (Ne.symm hpq)
    · exact h
  have hoddA : Odd a := Odd.of_dvd_nat hn hadvd
  have hoddB : Odd b := Odd.of_dvd_nat hn hbdvd
  have ha3 : 3 ≤ a := by
    have h2 : 2 ≤ a := le_trans hp.two_le (Nat.le_of_dvd (pow_pos hp.pos _) hpa)
    rcases hoddA with ⟨k, hk⟩; omega
  have hb3 : 3 ≤ b := by
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro h; rw [h, mul_zero] at hab; exact hn0 hab.symm)
    have h2 : 2 ≤ b := le_trans hq.two_le (Nat.le_of_dvd hb0 hqb)
    rcases hoddB with ⟨k, hk⟩; omega
  let fa := ZMod.castHom hadvd (ZMod a)
  let fb := ZMod.castHom hbdvd (ZMod b)
  -- the CRT map is injective
  have hinj : ∀ x y : ZMod n, fa x = fa y → fb x = fb y → x = y := by
    intro x y h1 h2
    rw [← sub_eq_zero]
    set z := x - y
    have hza : fa z = 0 := by simp [z, map_sub, h1]
    have hzb : fb z = 0 := by simp [z, map_sub, h2]
    rw [← ZMod.natCast_zmod_val z] at hza hzb ⊢
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at hza hzb
    rw [ZMod.natCast_eq_zero_iff]
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hza hzb
    rwa [hab] at this
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop 1 (b - 1)
  let t : ZMod n := k
  have hta : fa t = 1 := by
    simp only [t, map_natCast]
    have := (ZMod.natCast_eq_natCast_iff k 1 a).mpr hk1
    simpa using this
  have htb : fb t = -1 := by
    simp only [t, map_natCast]
    have := (ZMod.natCast_eq_natCast_iff k (b - 1) b).mpr hk2
    rw [this, Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  have h1a : (1 : ZMod a) ≠ -1 := zmod_one_ne_neg_one ha3
  have h1b : (1 : ZMod b) ≠ -1 := zmod_one_ne_neg_one hb3
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · apply hinj
    · simp [map_pow, hta]
    · simp [map_pow, htb]
  · intro h; apply h1b; rw [← htb, h, map_one]
  · intro h; have := congrArg fa h; rw [hta, map_neg, map_one] at this; exact h1a this
  · intro h; apply h1a; have := congrArg fa h; simpa using this

end CitySieve


namespace CitySieve

section
variable {n m : ℕ}

/-- Squares of a vector of units. -/
def sqv (x : Fin m → (ZMod n)ˣ) : Fin m → ZMod n := fun i => (x i : ZMod n) ^ 2

/-- Multiply coordinate `i` by `v`. -/
def mulAt (x : Fin m → (ZMod n)ˣ) (i : Fin m) (v : (ZMod n)ˣ) : Fin m → (ZMod n)ˣ :=
  Function.update x i (x i * v)

theorem sqv_mulAt (x : Fin m → (ZMod n)ˣ) (i : Fin m) (v : (ZMod n)ˣ) (hv : v * v = 1) :
    sqv (mulAt x i v) = sqv x := by
  funext j
  unfold sqv mulAt
  by_cases h : j = i
  · subst h
    simp only [Function.update_self, Units.val_mul]
    have : (v : ZMod n) * v = 1 := by rw [← Units.val_mul, hv, Units.val_one]
    calc ((x j : ZMod n) * v) ^ 2 = (x j : ZMod n) ^ 2 * ((v : ZMod n) * v) := by ring
      _ = (x j : ZMod n) ^ 2 := by rw [this, mul_one]
  · simp [Function.update_of_ne h]

theorem mulAt_mulAt (x : Fin m → (ZMod n)ˣ) (i : Fin m) (v : (ZMod n)ˣ) (hv : v * v = 1) :
    mulAt (mulAt x i v) i v = x := by
  funext j
  unfold mulAt
  by_cases h : j = i
  · subst h; simp [mul_assoc, hv]
  · simp [Function.update_of_ne h]

theorem prod_mulAt (x : Fin m → (ZMod n)ˣ) (S : Finset (Fin m)) (i : Fin m) (hi : i ∈ S)
    (v : (ZMod n)ˣ) :
    ∏ j ∈ S, ((mulAt x i v j : (ZMod n)ˣ) : ZMod n) = v * ∏ j ∈ S, (x j : ZMod n) := by
  rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S (fun j => (x j : ZMod n)) hi]
  have hrest : ∏ j ∈ S.erase i, ((mulAt x i v j : (ZMod n)ˣ) : ZMod n) =
      ∏ j ∈ S.erase i, (x j : ZMod n) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have : j ≠ i := Finset.ne_of_mem_erase hj
    simp [mulAt, Function.update_of_ne this]
  rw [hrest]
  simp [mulAt]
  ring

end

theorem dixon_half' {n : ℕ} [NeZero n] (hn : Odd n) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) {m : ℕ} (A : (Fin m → ZMod n) → Prop)
    (post : (Fin m → ZMod n) → Finset (Fin m) × ZMod n)
    (hpost : ∀ x : Fin m → (ZMod n)ˣ, A (fun i => (x i : ZMod n) ^ 2) →
      (post fun i => (x i : ZMod n) ^ 2).1.Nonempty ∧
      (post fun i => (x i : ZMod n) ^ 2).2 ^ 2 =
        ∏ i ∈ (post fun i => (x i : ZMod n) ^ 2).1, (x i : ZMod n) ^ 2) :
    count (fun x : Fin m → (ZMod n)ˣ => A fun i => (x i : ZMod n) ^ 2) ≤
      2 * count (fun x : Fin m → (ZMod n)ˣ => A (fun i => (x i : ZMod n) ^ 2) ∧
        (∏ i ∈ (post fun i => (x i : ZMod n) ^ 2).1, (x i : ZMod n)) ≠
          (post fun i => (x i : ZMod n) ^ 2).2 ∧
        (∏ i ∈ (post fun i => (x i : ZMod n) ^ 2).1, (x i : ZMod n)) ≠
          -(post fun i => (x i : ZMod n) ^ 2).2) := by
  classical
  unfold count
  have hs : ∀ x : Fin m → (ZMod n)ˣ, (fun i => (x i : ZMod n) ^ 2) = sqv x := fun _ => rfl
  simp only [hs]
  suffices hfin : (Finset.univ.filter fun x => A (sqv x)).card ≤
      2 * (Finset.univ.filter fun x => A (sqv x) ∧
        (∏ i ∈ (post (sqv x)).1, (x i : ZMod n)) ≠ (post (sqv x)).2 ∧
        (∏ i ∈ (post (sqv x)).1, (x i : ZMod n)) ≠ -(post (sqv x)).2).card by
    convert hfin using 3
  have hpost' : ∀ x : Fin m → (ZMod n)ˣ, A (sqv x) → (post (sqv x)).1.Nonempty := fun x h =>
    (hpost x h).1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- no relations: the acceptance set is empty
    have : (Finset.univ.filter fun x : Fin 0 → (ZMod n)ˣ => A (sqv x)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hA
      obtain ⟨⟨i, hi⟩, _⟩ := hpost' x hA
      exact absurd hi (Nat.not_lt_zero _)
    rw [this]; simp
  -- a square root of one other than ±1
  obtain ⟨t, ht2, ht1, htm1, h1m1⟩ := exists_nontrivial_sqrt_one hn hp hq hpq hpn hqn
  have htt : t * t = 1 := by rw [← sq]; exact ht2
  let u : (ZMod n)ˣ := ⟨t, t, htt, htt⟩
  let V : Finset (ZMod n)ˣ := {1, -1, u, -u}
  have hVsq : ∀ v ∈ V, v * v = 1 := by
    intro v hv
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp
    · simp
    · ext; simp [u, htt]
    · ext; simp [u, htt]
  have h2 : (2 : ZMod n) ≠ 0 := by
    intro h; apply h1m1
    have : (1 : ZMod n) + 1 = 0 := by rw [one_add_one_eq_two]; exact h
    linear_combination this
  have hu_ne : (u : ZMod n) ≠ -(u : ZMod n) := by
    intro h
    have : (2 : ZMod n) * t = 0 := by simp only [u] at h; linear_combination h
    have := congrArg (· * t) this
    simp only [zero_mul, mul_assoc, htt, mul_one] at this
    exact h2 this
  have hVcard : V.card = 4 := by
    have e1 : (1 : (ZMod n)ˣ) ≠ -1 := fun h => h1m1 (by simpa using congrArg Units.val h)
    have e2 : (1 : (ZMod n)ˣ) ≠ u := fun h => ht1 (by simpa [u] using (congrArg Units.val h).symm)
    have e3 : (1 : (ZMod n)ˣ) ≠ -u := fun h => htm1 (by
      have := congrArg Units.val h; simp [u] at this; linear_combination this)
    have e4 : (-1 : (ZMod n)ˣ) ≠ u := fun h => htm1 (by
      have := congrArg Units.val h; simp [u] at this; exact this.symm)
    have e5 : (-1 : (ZMod n)ˣ) ≠ -u := fun h => ht1 (by
      have := congrArg Units.val h; simp [u] at this; linear_combination -this)
    have e6 : u ≠ -u := fun h => hu_ne (by simpa using congrArg Units.val h)
    simp [V, Finset.card_insert_of_notMem, e1, e2, e3, e4, e5, e6]
  -- the coordinate that gets multiplied
  let idx : (Fin m → ZMod n) → Fin m := fun s =>
    if h : (post s).1.Nonempty then (post s).1.min' h else ⟨0, hm⟩
  let φ : (ZMod n)ˣ → (Fin m → (ZMod n)ˣ) → (Fin m → (ZMod n)ˣ) := fun v x =>
    mulAt x (idx (sqv x)) v
  have hsqφ : ∀ v ∈ V, ∀ x, sqv (φ v x) = sqv x := fun v hv x =>
    sqv_mulAt _ _ _ (hVsq v hv)
  have hφφ : ∀ v ∈ V, ∀ x, φ v (φ v x) = x := by
    intro v hv x
    show mulAt (φ v x) (idx (sqv (φ v x))) v = x
    rw [hsqφ v hv x]; exact mulAt_mulAt _ _ _ (hVsq v hv)
  -- good event
  let good : (Fin m → (ZMod n)ˣ) → Prop := fun x => A (sqv x) ∧
      (∏ i ∈ (post (sqv x)).1, (x i : ZMod n)) ≠ (post (sqv x)).2 ∧
      (∏ i ∈ (post (sqv x)).1, (x i : ZMod n)) ≠ -(post (sqv x)).2
  set G := Finset.univ.filter fun x : Fin m → (ZMod n)ˣ => A (sqv x)
  -- each v gives a bijection of the acceptance set
  have hclaim1 : ∀ v ∈ V, (G.filter fun x => good (φ v x)).card =
      (Finset.univ.filter good).card := by
    intro v hv
    refine Finset.card_bij' (fun x _ => φ v x) (fun x _ => φ v x) ?_ ?_ ?_ ?_
    · intro x hx; simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
    · intro x hx
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hφφ v hv x]
      refine ⟨?_, hx⟩
      have := hx.1; rw [← hsqφ v hv x] at this; exact this
    · intro x _; exact hφφ v hv x
    · intro x _; exact hφφ v hv x
  -- at least two of the four multipliers are good for each accepted x
  have hclaim2 : ∀ x ∈ G, 2 ≤ (V.filter fun v => good (φ v x)).card := by
    intro x hx
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hne := hpost' x hx
    set S := (post (sqv x)).1
    set y := (post (sqv x)).2
    set P := ∏ i ∈ S, (x i : ZMod n)
    have hidx : idx (sqv x) ∈ S := by
      show (if h : (post (sqv x)).1.Nonempty then (post (sqv x)).1.min' h else ⟨0, hm⟩) ∈ S
      rw [dif_pos hne]; exact Finset.min'_mem _ _
    have hPunit : IsUnit P := by
      exact ⟨∏ i ∈ S, x i, by simp [P]⟩
    have hgood : ∀ v ∈ V, good (φ v x) ↔ (v : ZMod n) * P ≠ y ∧ (v : ZMod n) * P ≠ -y := by
      intro v hv
      simp only [good, hsqφ v hv x]
      have : ∏ i ∈ S, ((φ v x i : (ZMod n)ˣ) : ZMod n) = v * P := prod_mulAt _ _ _ hidx _
      rw [this]; simp only [hx, true_and, ne_eq]; exact Iff.rfl
    have hbad : (V.filter fun v => ¬ good (φ v x)).card ≤ 2 := by
      have hsub : (V.filter fun v => ¬ good (φ v x)) ⊆
          (V.filter fun v : (ZMod n)ˣ => (v : ZMod n) * P = y) ∪
            (V.filter fun v : (ZMod n)ˣ => (v : ZMod n) * P = -y) := by
        intro v hv
        simp only [Finset.mem_filter] at hv
        rw [hgood v hv.1, not_and_or, not_not, not_not] at hv
        simp only [Finset.mem_union, Finset.mem_filter]
        rcases hv.2 with h | h
        · exact Or.inl ⟨hv.1, h⟩
        · exact Or.inr ⟨hv.1, h⟩
      have hone : ∀ c : ZMod n, (V.filter fun v : (ZMod n)ˣ => (v : ZMod n) * P = c).card ≤ 1 := by
        intro c
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        have : (a : ZMod n) * P = b * P := by rw [ha.2, hb.2]
        exact Units.ext (hPunit.mul_right_cancel this)
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ 1 + 1 := add_le_add (hone y) (hone (-y))
    have := Finset.card_filter_add_card_filter_not (s := V) (fun v => good (φ v x))
    omega
  -- double counting
  have hdouble : ∑ v ∈ V, (G.filter fun x => good (φ v x)).card =
      ∑ x ∈ G, (V.filter fun v => good (φ v x)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hL : ∑ v ∈ V, (G.filter fun x => good (φ v x)).card = 4 * (Finset.univ.filter good).card := by
    rw [Finset.sum_congr rfl hclaim1, Finset.sum_const, hVcard, smul_eq_mul]
  have hR : 2 * G.card ≤ ∑ x ∈ G, (V.filter fun v => good (φ v x)).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hclaim2
  show G.card ≤ 2 * (Finset.univ.filter good).card
  omega

end CitySieve

open CitySieve


theorem solution {n : ℕ} [NeZero n] (hn : Odd n) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) {m : ℕ} (A : (Fin m → ZMod n) → Prop)
    (post : (Fin m → ZMod n) → Finset (Fin m) × ZMod n)
    (hpost : ∀ x : Fin m → (ZMod n)ˣ, A (fun i => (x i : ZMod n) ^ 2) →
      (post fun i => (x i : ZMod n) ^ 2).1.Nonempty ∧
      (post fun i => (x i : ZMod n) ^ 2).2 ^ 2 =
        ∏ i ∈ (post fun i => (x i : ZMod n) ^ 2).1, (x i : ZMod n) ^ 2) :
    count (fun x : Fin m → (ZMod n)ˣ => A fun i => (x i : ZMod n) ^ 2) ≤
      2 * count (fun x : Fin m → (ZMod n)ˣ => A (fun i => (x i : ZMod n) ^ 2) ∧
        (∏ i ∈ (post fun i => (x i : ZMod n) ^ 2).1, (x i : ZMod n)) ≠
          (post fun i => (x i : ZMod n) ^ 2).2 ∧
        (∏ i ∈ (post fun i => (x i : ZMod n) ^ 2).1, (x i : ZMod n)) ≠
          -(post fun i => (x i : ZMod n) ^ 2).2) := by
  exact CitySieve.dixon_half' hn hp hq hpq hpn hqn A post hpost
