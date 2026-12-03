-- Prove2me | solution 1 for RevisitXor.lemma_6_mean
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:50:43.534809+00:00
-- url     : https://prove2.me/submissions/7dfcbd54-a64a-4454-8cfd-e75bbdc479ed

import Mathlib
import Definitions.hex_fb.hex_48.Def_RevisitXor_validSeqs

open RevisitXor

lemma rx6m_sgn0 : sgn 0 = 1 := by simp [sgn]

lemma rx6m_sgn1 : sgn 1 = -1 := by simp [sgn, ZMod.val_one]

lemma rx6m_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma rx6m_sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases rx6m_cases a with rfl | rfl <;> rcases rx6m_cases b with rfl | rfl <;>
    simp [rx6m_sgn0, rx6m_sgn1, show (1 : ZMod 2) + 1 = 0 from rfl]

lemma rx6m_sgn_sq (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases rx6m_cases a with rfl | rfl <;> simp [rx6m_sgn0, rx6m_sgn1]

lemma rx6m_sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, rx6m_sgn_add, ih]

lemma rx6m_orth {m : ℕ} (v : Cube m) :
    ∑ z : Cube m, sgn (v ⬝ᵥ z) = if v = 0 then (Fintype.card (Cube m) : ℝ) else 0 := by
  have h1 : ∀ z : Cube m, sgn (v ⬝ᵥ z) = ∏ i, sgn (v i * z i) := fun z => by
    simp only [dotProduct]; exact rx6m_sgn_sum _ _
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i c => sgn (v i * c))]
  split_ifs with hv
  · subst hv
    simp [rx6m_sgn0, Fintype.card_fin]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have : v i = 1 := by
      rcases rx6m_cases (v i) with h | h
      · exact absurd h hi
      · exact h
    rw [this]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide]
    simp [rx6m_sgn0, rx6m_sgn1]

lemma rx6m_sgn_abs (a : ZMod 2) : |sgn a| ≤ 1 := by
  rcases rx6m_cases a with rfl | rfl <;> simp [rx6m_sgn0, rx6m_sgn1]

lemma rx6m_wDir_abs {m : ℕ} (h : Cube m × Cube m → ZMod 2) (y z : Cube m) :
    |wDir h y z| ≤ 1 := by
  have hN : (0 : ℝ) < (Fintype.card (Cube m) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold wDir
  rw [abs_mul, abs_inv, abs_of_pos hN, inv_mul_le_iff₀ hN, mul_one]
  calc |∑ x : Cube m, sgn (x ⬝ᵥ z + h (x, y))|
      ≤ ∑ x : Cube m, |sgn (x ⬝ᵥ z + h (x, y))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Cube m, (1 : ℝ) := Finset.sum_le_sum fun x _ => rx6m_sgn_abs _
    _ = _ := by simp

lemma rx6m_row {m : ℕ} (h : Cube m × Cube m → ZMod 2) (y : Cube m) :
    ∑ z : Cube m, wDir h y z = sgn (h (0, y)) := by
  have hN : (0 : ℝ) < (Fintype.card (Cube m) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [wDir, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [rx6m_sgn_add, ← Finset.sum_mul, rx6m_orth]
  rw [Finset.sum_eq_single (0 : Cube m)]
  · simp only [if_true]; field_simp
  · intro x _ hx; simp [hx]
  · simp


lemma rx6m_fiber {α : Type*} [Fintype α] [DecidableEq α] (f : α × α → ℝ) (a b : α) :
    ∑ p ∈ (Finset.univ : Finset α).offDiag.filter (fun p => s(p.1, p.2) = s(a, b)), f p =
      if a = b then 0 else f (a, b) + f (b, a) := by
  split_ifs with hab
  · subst hab
    apply Finset.sum_eq_zero
    intro _ hp
    simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff] at hp
    exfalso; rcases hp with ⟨⟨_, _, hne⟩, h | h⟩ <;> exact hne (h.1.trans h.2.symm)
  · have hs : (Finset.univ : Finset α).offDiag.filter (fun p => s(p.1, p.2) = s(a, b)) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨Ne.symm hab, Or.inr ⟨rfl, rfl⟩⟩
    rw [hs, Finset.sum_pair]
    intro hc; simp only [Prod.mk.injEq] at hc; exact hab hc.1

lemma rx6m_wEdge {m : ℕ} (h : Cube m × Cube m → ZMod 2) (e : Sym2 (Cube m)) :
    wEdge h e = ∑ p ∈ (Finset.univ : Finset (Cube m)).offDiag.filter
      (fun p => s(p.1, p.2) = e), wDir h p.1 p.2 := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [rx6m_fiber (fun p => wDir h p.1 p.2) a b]
    simp [wEdge]

lemma rx6m_two {m : ℕ} (e : Sym2 (Cube m)) (he : ¬ e.IsDiag) :
    ∑ p ∈ (Finset.univ : Finset (Cube m)).offDiag.filter
      (fun p => s(p.1, p.2) = e), (1 : ℝ) = 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [rx6m_fiber (fun _ => (1 : ℝ)) a b]
    have : a ≠ b := by simpa using he
    simp [this]; norm_num

lemma rx6m_perm {α : Type*} [DecidableEq α] (a b c d : α) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm α, σ a = c ∧ σ b = d := by
  refine ⟨(Equiv.swap a c).trans (Equiv.swap (Equiv.swap a c b) d), ?_, ?_⟩
  · have h1 : Equiv.swap a c b ≠ c := by
      intro hc
      have := congrArg (Equiv.swap a c) hc
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact hab this.symm
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne h1.symm hcd
  · simp [Equiv.swap_apply_left]

lemma rx6m_card_le {m : ℕ} (i : Fin (2 ^ m / 2)) (a b c d : Cube m) (hab : a ≠ b) (hcd : c ≠ d) :
    ((validSeqs m).filter (fun xs => xs i = s(a, b))).card ≤
      ((validSeqs m).filter (fun xs => xs i = s(c, d))).card := by
  obtain ⟨σ, hσa, hσb⟩ := rx6m_perm a b c d hab hcd
  refine Finset.card_le_card_of_injOn (fun xs j => Sym2.map σ (xs j)) ?_ ?_
  · intro xs hxs
    simp only [validSeqs, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      IsEdgeSeq] at hxs ⊢
    obtain ⟨⟨hd, hdisj⟩, hi⟩ := hxs
    refine ⟨⟨fun j => ?_, fun j k hjk v hv hv' => ?_⟩, ?_⟩
    · rw [Sym2.isDiag_map σ.injective]; exact hd j
    · rw [Sym2.mem_map] at hv hv'
      obtain ⟨u, hu, rfl⟩ := hv
      obtain ⟨u', hu', hu'e⟩ := hv'
      rw [σ.injective hu'e] at hu'
      exact hdisj j k hjk u hu hu'
    · show Sym2.map σ (xs i) = _
      rw [hi, Sym2.map_pair_eq, hσa, hσb]
  · intro xs _ ys _ hxy
    funext j
    exact Sym2.map.injective σ.injective (congrFun hxy j)

lemma rx6m_offDiag {α : Type*} [Fintype α] [DecidableEq α] (f : α × α → ℝ) :
    ∑ p ∈ (Finset.univ : Finset α).offDiag, f p = ∑ y, (∑ z, f (y, z) - f (y, y)) := by
  have := Finset.sum_union (f := f) (Finset.disjoint_diag_offDiag (Finset.univ : Finset α))
  rw [Finset.diag_union_offDiag, Finset.sum_product] at this
  rw [Finset.sum_sub_distrib, this, Finset.sum_diag Finset.univ f]
  ring

lemma rx6m_swap {m : ℕ} (i : Fin (2 ^ m / 2)) (g : Cube m × Cube m → ℝ) :
    ∑ xs ∈ validSeqs m, ∑ p ∈ (Finset.univ : Finset (Cube m)).offDiag.filter
      (fun p => s(p.1, p.2) = xs i), g p =
    ∑ p ∈ (Finset.univ : Finset (Cube m)).offDiag,
      g p * (((validSeqs m).filter (fun xs => xs i = s(p.1, p.2))).card : ℝ) := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun xs _ => ?_
  by_cases hx : xs i = s(p.1, p.2)
  · simp [hx]
  · have : ¬ s(p.1, p.2) = xs i := fun h => hx h.symm
    simp [hx, this]

lemma rx6m_key {m : ℕ} (h : Cube m × Cube m → ZMod 2) (i : Fin (2 ^ m / 2)) (a b : Cube m)
    (hab : a ≠ b) :
    ((Finset.univ : Finset (Cube m)).offDiag.card : ℝ) *
        ∑ xs ∈ validSeqs m, wEdge h (xs i) =
      2 * (validSeqs m).card *
        ∑ p ∈ (Finset.univ : Finset (Cube m)).offDiag, wDir h p.1 p.2 := by
  set K : ℝ := (((validSeqs m).filter (fun xs => xs i = s(a, b))).card : ℝ)
  have hK : ∀ p ∈ (Finset.univ : Finset (Cube m)).offDiag,
      (((validSeqs m).filter (fun xs => xs i = s(p.1, p.2))).card : ℝ) = K := by
    intro p hp
    have hp' : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have := le_antisymm (rx6m_card_le i _ _ a b hp' hab) (rx6m_card_le i a b _ _ hab hp')
    simp only [K]; exact_mod_cast this
  have h1 : ∑ xs ∈ validSeqs m, wEdge h (xs i) =
      K * ∑ p ∈ (Finset.univ : Finset (Cube m)).offDiag, wDir h p.1 p.2 := by
    simp_rw [rx6m_wEdge]
    rw [rx6m_swap i (fun p => wDir h p.1 p.2), Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [hK p hp, mul_comm]
  have h2 : 2 * ((validSeqs m).card : ℝ) =
      K * ((Finset.univ : Finset (Cube m)).offDiag.card : ℝ) := by
    have : ∑ xs ∈ validSeqs m, (2 : ℝ) = ∑ xs ∈ validSeqs m, ∑ p ∈
        (Finset.univ : Finset (Cube m)).offDiag.filter (fun p => s(p.1, p.2) = xs i), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun xs hxs => (rx6m_two _ ?_).symm
      simp only [validSeqs, Finset.mem_filter, Finset.mem_univ, true_and, IsEdgeSeq] at hxs
      exact hxs.1 i
    rw [rx6m_swap i (fun _ => (1 : ℝ))] at this
    simp only [Finset.sum_const, nsmul_eq_mul, one_mul] at this
    rw [mul_comm, this, Finset.sum_congr rfl hK, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, h2]; ring

theorem solution (m : ℕ) (h : Cube m × Cube m → ZMod 2) :
    avg (validSeqs m) (W h) ≤ 3 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [avg, W]
  have hM : 2 * (2 ^ m / 2) = 2 ^ m := Nat.mul_div_cancel' (dvd_pow_self 2 hm.ne')
  set n := 2 ^ m / 2 with hn
  have hn1 : 1 ≤ n := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hab : (0 : Cube m) ≠ Pi.single ⟨0, hm⟩ 1 := by
    intro hc
    have := congrFun hc ⟨0, hm⟩
    simp at this
  set P := (Finset.univ : Finset (Cube m)).offDiag with hP
  set T := ∑ p ∈ P, wDir h p.1 p.2 with hT
  have hPc : (P.card : ℝ) = 2 * n * (2 * n - 1) := by
    have h2 : (Finset.univ : Finset (Cube m)).card = 2 * n := by
      rw [Finset.card_univ, hM]; simp
    rw [hP, Finset.offDiag_card, h2]
    have : 2 * n ≤ 2 * n * (2 * n) := Nat.le_mul_of_pos_right _ (by omega)
    push_cast [Nat.cast_sub this]
    ring
  have hT1 : T ≤ 2 * (2 * n) := by
    rw [hT, rx6m_offDiag (fun p => wDir h p.1 p.2)]
    calc ∑ y : Cube m, (∑ z, wDir h y z - wDir h y y) ≤ ∑ _y : Cube m, (2 : ℝ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [rx6m_row]
          have := rx6m_sgn_abs (h (0, y))
          have := rx6m_wDir_abs h y y
          rw [abs_le] at *
          linarith
      _ = 2 * (2 * n) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have : Fintype.card (Cube m) = 2 * n := by rw [hM]; simp
          rw [this]; push_cast; ring
  have hT2 : T ≤ P.card := by
    calc T ≤ ∑ _p ∈ P, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => (abs_le.mp (rx6m_wDir_abs h p.1 p.2)).2
      _ = P.card := by simp
  have hsum : (P.card : ℝ) * ∑ xs ∈ validSeqs m, W h xs =
      n * (2 * (validSeqs m).card * T) := by
    simp only [W]
    rw [Finset.sum_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => rx6m_key h i 0 _ hab]
    simp [hn, hT, hP]
  unfold avg
  rcases Nat.eq_zero_or_pos (validSeqs m).card with h0 | hpos
  · simp [h0]
  have hV : (0 : ℝ) < (validSeqs m).card := by exact_mod_cast hpos
  have hPpos : (0 : ℝ) < P.card := by
    rw [hPc]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  rw [inv_mul_le_iff₀ hV]
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hT3 : T ≤ 3 * (2 * n - 1) := by
    rcases eq_or_lt_of_le hn1 with h1 | h1
    · rw [hPc, ← h1] at hT2; push_cast at hT2; linarith
    · have : (2 : ℝ) ≤ n := by exact_mod_cast h1
      linarith
  refine le_of_mul_le_mul_left ?_ hPpos
  rw [hsum, hPc]
  have : (0 : ℝ) ≤ 2 * n * (validSeqs m).card := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hT3 this]
