-- Prove2me | solution 1 for FullHolant.Supplement.theorem_F_6_27_step3_perfect_equality_matching
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:13:17.148741+00:00
-- url     : https://prove2.me/submissions/41195b24-abfc-4e54-aadb-3f3004c014de

import Mathlib

set_option autoImplicit false

namespace FullHolantF627S3

variable {n : ℕ}

def e2 (p q : Fin n) : Fin n → Bool :=
  Function.update (Function.update (fun _ : Fin n => false) p true) q true

def C (f : (Fin n → Bool) → ℂ) (i j : Fin n) (s : ℂ) (x : Fin n → Bool) : ℂ :=
  f (Function.update (Function.update x i false) j false) -
    s * f (Function.update (Function.update x i true) j true)

def HM (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
    (∀ a, a ≠ i → a ≠ j → σ a ≠ a ∧ σ a ≠ i ∧ σ a ≠ j ∧ σ (σ a) = a) ∧
    ∀ s ∈ Φ, (∃ x, C f i j s x ≠ 0) →
      ∀ x, (C f i j s x ≠ 0 ↔ ∀ a, a ≠ i → a ≠ j → x a = x (σ a))

theorem e2_apply (p q k : Fin n) : e2 p q k = true ↔ k = p ∨ k = q := by
  unfold e2
  by_cases hq : k = q
  · subst hq; simp
  · by_cases hp : k = p
    · subst hp; simp [Function.update_of_ne hq]
    · simp [hp, hq]

theorem e2_comm (p q : Fin n) : e2 p q = e2 q p := by
  funext k
  rw [Bool.eq_iff_iff, e2_apply, e2_apply, or_comm]

theorem upd_false (x : Fin n → Bool) (i j : Fin n) (hi : x i = false) (hj : x j = false) :
    Function.update (Function.update x i false) j false = x := by
  funext k
  by_cases hkj : k = j
  · subst hkj; rw [Function.update_self, hj]
  · by_cases hki : k = i
    · subst hki; rw [Function.update_of_ne hkj, Function.update_self, hi]
    · rw [Function.update_of_ne hkj, Function.update_of_ne hki]

theorem e2_false (p q k : Fin n) (hp : k ≠ p) (hq : k ≠ q) : e2 p q k = false := by
  rw [← Bool.not_eq_true, e2_apply]; rintro (h | h); exact hp h; exact hq h

theorem upd_true_apply (x : Fin n → Bool) (i j k : Fin n) (hi : k ≠ i) (hj : k ≠ j) :
    Function.update (Function.update x i true) j true k = x k := by
  rw [Function.update_of_ne hj, Function.update_of_ne hi]

theorem two_phase (A B s t : ℂ) (hA : A ≠ 0) (hst : s ≠ t) (h1 : A - s * B = 0)
    (h2 : A - t * B = 0) : False := by
  have hB : (s - t) * B = 0 := by linear_combination h2 - h1
  have hB0 : B = 0 := (mul_eq_zero.mp hB).resolve_left (sub_ne_zero.mpr hst)
  apply hA; rw [hB0, mul_zero, sub_zero] at h1; exact h1

theorem three_phase (A₁ B₁ A₂ B₂ s₁ s₂ s₃ : ℂ) (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0)
    (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃) :
    ∃ s ∈ ({s₁, s₂, s₃} : Set ℂ), A₁ - s * B₁ ≠ 0 ∧ A₂ - s * B₂ ≠ 0 := by
  by_contra hc
  push Not at hc
  have c1 := hc s₁ (by simp)
  have c2 := hc s₂ (by simp)
  have c3 := hc s₃ (by simp)
  by_cases a1 : A₁ - s₁ * B₁ = 0 <;> by_cases a2 : A₁ - s₂ * B₁ = 0 <;>
    by_cases a3 : A₁ - s₃ * B₁ = 0
  · exact two_phase _ _ _ _ hA₁ h12 a1 a2
  · exact two_phase _ _ _ _ hA₁ h12 a1 a2
  · exact two_phase _ _ _ _ hA₁ h13 a1 a3
  · exact two_phase _ _ _ _ hA₂ h23 (c2 a2) (c3 a3)
  · exact two_phase _ _ _ _ hA₁ h23 a2 a3
  · exact two_phase _ _ _ _ hA₂ h13 (c1 a1) (c3 a3)
  · exact two_phase _ _ _ _ hA₂ h12 (c1 a1) (c2 a2)
  · exact two_phase _ _ _ _ hA₂ h12 (c1 a1) (c2 a2)

section
variable (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ) (s₁ s₂ s₃ : ℂ) (h₁ : s₁ ∈ Φ) (h₂ : s₂ ∈ Φ)
  (h₃ : s₃ ∈ Φ) (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃) (hM : HM f Φ)
  (hF0 : f (fun _ => false) ≠ 0)
include h₁ h₂ h₃ h12 h23 h13 hF0

/-- In an `(i, j)`-contraction, a nonzero weight-two coefficient `a_pt` pairs `p` with `t`. -/
theorem partner (i j : Fin n) (σ : Fin n → Fin n)
    (hσfix : ∀ a, a ≠ i → a ≠ j → σ a ≠ a)
    (hσ : ∀ s ∈ Φ, (∃ x, C f i j s x ≠ 0) →
      ∀ x, (C f i j s x ≠ 0 ↔ ∀ a, a ≠ i → a ≠ j → x a = x (σ a)))
    (p t : Fin n) (hpi : p ≠ i) (hpj : p ≠ j) (hti : t ≠ i) (htj : t ≠ j) (htp : t ≠ p)
    (hft : f (e2 p t) ≠ 0) : σ p = t := by
  have upd0 : Function.update (Function.update (fun _ : Fin n => false) i false) j false =
      fun _ => false := upd_false _ i j rfl rfl
  have ex0 : Function.update (Function.update (e2 p t) i false) j false = e2 p t :=
    upd_false _ i j (e2_false p t i (Ne.symm hpi) (Ne.symm hti))
      (e2_false p t j (Ne.symm hpj) (Ne.symm htj))
  obtain ⟨s, hsΦ', hs0, hsx⟩ := three_phase (f (fun _ => false))
    (f (Function.update (Function.update (fun _ : Fin n => false) i true) j true))
    (f (e2 p t)) (f (Function.update (Function.update (e2 p t) i true) j true)) s₁ s₂ s₃ hF0 hft
    h12 h23 h13
  have hsΦ : s ∈ Φ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsΦ'
    rcases hsΦ' with rfl | rfl | rfl <;> assumption
  have hnz : ∃ y, C f i j s y ≠ 0 := ⟨fun _ => false, by unfold C; rw [upd0]; exact hs0⟩
  have hxs' : C f i j s (e2 p t) ≠ 0 := by unfold C; rw [ex0]; exact hsx
  have hcos := (hσ s hsΦ hnz (e2 p t)).mp hxs' p hpi hpj
  have hxp : e2 p t p = true := (e2_apply p t p).mpr (Or.inl rfl)
  rw [hxp, eq_comm, e2_apply] at hcos
  rcases hcos with h | h
  · exact absurd h (hσfix p hpi hpj)
  · exact h

include hM

/-- Step 2: `W_f` is a matching. -/
theorem wmatch (hn : 5 ≤ n) (p q r : Fin n) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hq : f (e2 p q) ≠ 0) (hr : f (e2 p r) ≠ 0) : False := by
  classical
  have hcard : 1 < (Finset.univ \ {p, q, r} : Finset (Fin n)).card := by
    have h3 : ({p, q, r} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) {p, q, r}
    rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at this
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hi hj
  obtain ⟨σ, hσp, hσ⟩ := hM i j hij
  have hfix : ∀ a, a ≠ i → a ≠ j → σ a ≠ a := fun a ha hb => (hσp a ha hb).1
  have e1 := partner f Φ s₁ s₂ s₃ h₁ h₂ h₃ h12 h23 h13 hF0 i j σ hfix hσ p q
    (fun h => hi.1 h.symm) (fun h => hj.1 h.symm) (fun h => hi.2.1 h.symm)
    (fun h => hj.2.1 h.symm) (Ne.symm hpq) hq
  have e2' := partner f Φ s₁ s₂ s₃ h₁ h₂ h₃ h12 h23 h13 hF0 i j σ hfix hσ p r
    (fun h => hi.1 h.symm) (fun h => hj.1 h.symm) (fun h => hi.2.2 h.symm)
    (fun h => hj.2.2 h.symm) (Ne.symm hpr) hr
  exact hqr (e1.symm.trans e2')

/-- Equation (F.30): an edge of `W_f` is a global equality constraint. -/
theorem weq (hn : 5 ≤ n) (p q : Fin n) (hW : f (e2 p q) ≠ 0) :
    ∀ z : Fin n → Bool, f z ≠ 0 → z p = z q := by
  classical
  intro z hz
  by_contra hzpq
  have hpq : p ≠ q := by rintro rfl; exact hzpq rfl
  have hcard : 2 < (Finset.univ \ {p, q} : Finset (Fin n)).card := by
    have h2 : ({p, q} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) {p, q}
    rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at this
    omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at ha hb hc
  obtain ⟨i, j, hi, hj, hij, hzij⟩ : ∃ i j : Fin n, (i ≠ p ∧ i ≠ q) ∧ (j ≠ p ∧ j ≠ q) ∧ i ≠ j ∧
      z i = z j := by
    by_cases e1 : z a = z b
    · exact ⟨a, b, ha, hb, hab, e1⟩
    · by_cases e2 : z a = z c
      · exact ⟨a, c, ha, hc, hac, e2⟩
      · refine ⟨b, c, hb, hc, hbc, ?_⟩
        revert e1 e2; cases z a <;> cases z b <;> cases z c <;> simp
  obtain ⟨σ, hσp, hσ⟩ := hM i j hij
  have hfix : ∀ a, a ≠ i → a ≠ j → σ a ≠ a := fun a ha hb => (hσp a ha hb).1
  have hpi : p ≠ i := fun h => hi.1 h.symm
  have hpj : p ≠ j := fun h => hj.1 h.symm
  have hσq := partner f Φ s₁ s₂ s₃ h₁ h₂ h₃ h12 h23 h13 hF0 i j σ hfix hσ p q hpi hpj
    (fun h => hi.2 h.symm) (fun h => hj.2 h.symm) (Ne.symm hpq) hW
  have hvan : ∀ s ∈ Φ, C f i j s z = 0 := by
    intro s hs
    by_contra hne
    have hcos := (hσ s hs ⟨z, hne⟩ z).mp hne p hpi hpj
    rw [hσq] at hcos
    exact hzpq hcos
  have v1 := hvan s₁ h₁
  have v2 := hvan s₂ h₂
  unfold C at v1 v2
  have hlift : f (Function.update (Function.update z i true) j true) = 0 := by
    have hB : (s₂ - s₁) * f (Function.update (Function.update z i true) j true) = 0 := by
      linear_combination v1 - v2
    exact (mul_eq_zero.mp hB).resolve_left (sub_ne_zero.mpr (Ne.symm h12))
  have hlift0 : f (Function.update (Function.update z i false) j false) = 0 := by
    rw [hlift, mul_zero, sub_zero] at v1; exact v1
  have hzself : Function.update (Function.update z i (z i)) j (z j) = z := by
    rw [Function.update_eq_self, Function.update_eq_self]
  apply hz
  rw [← hzself]
  rcases hb' : z i with _ | _
  · rw [← hzij, hb']; exact hlift0
  · rw [← hzij, hb']; exact hlift

/-- Step 3: `W_f` is perfect. -/
theorem perfect (hn : 6 ≤ n) (u v : Fin n) (huv : u ≠ v) (hE : f (e2 u v) ≠ 0) :
    ∀ w : Fin n, ∃ t, t ≠ w ∧ f (e2 w t) ≠ 0 := by
  classical
  have hn5 : 5 ≤ n := by omega
  have hEq := weq f Φ s₁ s₂ s₃ h₁ h₂ h₃ h12 h23 h13 hM hF0 hn5 u v hE
  -- a string with `x u = true` and `x v = false` is unsupported
  have kill : ∀ x : Fin n → Bool, x u = true → x v = false → f x = 0 := by
    intro x hu hv
    by_contra h
    have := hEq x h
    rw [hu, hv] at this
    exact Bool.noConfusion this
  -- facts about a `(u, k)`-contraction
  have uk : ∀ k : Fin n, k ≠ u → k ≠ v → ∃ σ : Fin n → Fin n,
      (∀ a, a ≠ u → a ≠ k → σ a ≠ a ∧ σ a ≠ u ∧ σ a ≠ k ∧ σ (σ a) = a) ∧
      ∀ p q : Fin n, p ≠ u → p ≠ k → p ≠ v → q ≠ u → q ≠ k → q ≠ v → σ p = q →
        f (e2 p q) ≠ 0 := by
    intro k hku hkv
    obtain ⟨σ, hσp, hσ⟩ := hM u k (Ne.symm hku)
    refine ⟨σ, hσp, ?_⟩
    intro p q hpu hpk hpv hqu hqk hqv hσpq
    have hpq : p ≠ q := by intro h; subst h; exact (hσp p hpu hpk).1 hσpq
    have hσqp : σ q = p := by rw [← hσpq]; exact (hσp p hpu hpk).2.2.2
    -- the contraction is nonzero at the all-zero string
    have hnz : ∃ y, C f u k s₁ y ≠ 0 := by
      refine ⟨fun _ => false, ?_⟩
      unfold C
      rw [upd_false _ u k rfl rfl]
      have : f (Function.update (Function.update (fun _ : Fin n => false) u true) k true) = 0 :=
        kill _ (by rw [Function.update_of_ne (Ne.symm hku), Function.update_self])
          (by rw [upd_true_apply _ _ _ _ (Ne.symm huv) (fun h => hkv h.symm)])
      rw [this, mul_zero, sub_zero]; exact hF0
    -- `e_p + e_q` lies in the matching coset
    have hcos : ∀ a, a ≠ u → a ≠ k → e2 p q a = e2 p q (σ a) := by
      intro a hau hak
      by_cases hap : a = p
      · subst hap; rw [hσpq]
        rw [(e2_apply _ _ _).mpr (Or.inl rfl), (e2_apply _ _ _).mpr (Or.inr rfl)]
      · by_cases haq : a = q
        · subst haq; rw [hσqp]
          rw [(e2_apply _ _ _).mpr (Or.inl rfl), (e2_apply _ _ _).mpr (Or.inr rfl)]
        · rw [e2_false p q a hap haq]
          symm
          apply e2_false
          · intro h; apply haq; rw [← (hσp a hau hak).2.2.2, h]; exact hσpq
          · intro h; apply hap; rw [← (hσp a hau hak).2.2.2, h]; exact hσqp
    have hval := (hσ s₁ h₁ hnz (e2 p q)).mpr hcos
    unfold C at hval
    rw [upd_false _ u k (e2_false p q u (Ne.symm hpu) (Ne.symm hqu))
      (e2_false p q k (Ne.symm hpk) (Ne.symm hqk))] at hval
    have h4 : f (Function.update (Function.update (e2 p q) u true) k true) = 0 :=
      kill _ (by rw [Function.update_of_ne (Ne.symm hku), Function.update_self])
        (by rw [upd_true_apply _ _ _ _ (Ne.symm huv) (fun h => hkv h.symm)]
            exact e2_false p q v (Ne.symm hpv) (Ne.symm hqv))
    rw [h4, mul_zero, sub_zero] at hval
    exact hval
  -- Step A: find a `W_f`-edge `{k, ℓ}` inside `R = [n] \ {u, v}`
  have hcard : 3 < (Finset.univ \ {u, v} : Finset (Fin n)).card := by
    have h2 : ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) {u, v}
    rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at this
    omega
  obtain ⟨k0, hk0⟩ := (Finset.card_pos.mp (by omega : 0 < (Finset.univ \ {u, v} : Finset (Fin n)).card))
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hk0
  have hcard3 : 2 < (Finset.univ \ {u, v, k0} : Finset (Fin n)).card := by
    have h3 : ({u, v, k0} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) {u, v, k0}
    rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at this
    omega
  obtain ⟨a, ha, b, hb, -, -, hab, -, -⟩ := Finset.two_lt_card.mp hcard3
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at ha hb
  obtain ⟨σ0, hσ0p, hσ0W⟩ := uk k0 hk0.1 hk0.2
  obtain ⟨k, hku, hkv, hkk0, hσk⟩ : ∃ k : Fin n, k ≠ u ∧ k ≠ v ∧ k ≠ k0 ∧ σ0 k ≠ v := by
    by_cases hav : σ0 a = v
    · refine ⟨b, hb.1, hb.2.1, hb.2.2, ?_⟩
      intro hbv
      apply hab
      rw [← (hσ0p a ha.1 ha.2.2).2.2.2, ← (hσ0p b hb.1 hb.2.2).2.2.2, hav, hbv]
    · exact ⟨a, ha.1, ha.2.1, ha.2.2, hav⟩
  set ℓ := σ0 k with hℓ
  have hℓu : ℓ ≠ u := (hσ0p k hku hkk0).2.1
  have hℓk0 : ℓ ≠ k0 := (hσ0p k hku hkk0).2.2.1
  have hℓk : ℓ ≠ k := (hσ0p k hku hkk0).1
  have hkℓ : f (e2 k ℓ) ≠ 0 := hσ0W k ℓ hku hkk0 hkv hℓu hℓk0 hσk rfl
  -- Step B: in the `(u, k)`-contraction, `ℓ` is matched to `v`
  obtain ⟨σ, hσp, hσW⟩ := uk k hku hkv
  have hσℓ : σ ℓ = v := by
    by_contra hne
    have h1 : f (e2 ℓ (σ ℓ)) ≠ 0 :=
      hσW ℓ (σ ℓ) hℓu (hℓk) hσk (hσp ℓ hℓu hℓk).2.1 (hσp ℓ hℓu hℓk).2.2.1 hne rfl
    have h2 : f (e2 ℓ k) ≠ 0 := by rw [e2_comm]; exact hkℓ
    exact wmatch f Φ s₁ s₂ s₃ h₁ h₂ h₃ h12 h23 h13 hM hF0 hn5 ℓ (σ ℓ) k
      (Ne.symm (hσp ℓ hℓu hℓk).1) hℓk (hσp ℓ hℓu hℓk).2.2.1 h1 h2
  -- Step C: every vertex has a `W_f`-partner
  intro w
  by_cases hwu : w = u
  · subst hwu; exact ⟨v, Ne.symm huv, hE⟩
  by_cases hwv : w = v
  · subst hwv; exact ⟨u, huv, by rw [e2_comm]; exact hE⟩
  by_cases hwk : w = k
  · subst hwk; exact ⟨ℓ, hℓk, hkℓ⟩
  by_cases hwℓ : w = ℓ
  · rw [hwℓ]; exact ⟨k, Ne.symm hℓk, by rw [e2_comm]; exact hkℓ⟩
  have hσwv : σ w ≠ v := by
    intro h
    apply hwℓ
    rw [← (hσp w hwu hwk).2.2.2, ← (hσp ℓ hℓu hℓk).2.2.2, h, hσℓ]
  exact ⟨σ w, (hσp w hwu hwk).1,
    hσW w (σ w) hwu hwk hwv (hσp w hwu hwk).2.1 (hσp w hwu hwk).2.2.1 hσwv rfl⟩

end

end FullHolantF627S3

open FullHolantF627S3 in
theorem solution {n : ℕ} (hn : 6 ≤ n) (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ)
    (s₁ s₂ s₃ : ℂ) (h₁ : s₁ ∈ Φ) (h₂ : s₂ ∈ Φ) (h₃ : s₃ ∈ Φ)
    (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃)
    (hmatch : ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
      (∀ a, a ≠ i → a ≠ j → σ a ≠ a ∧ σ a ≠ i ∧ σ a ≠ j ∧ σ (σ a) = a) ∧
      ∀ s ∈ Φ, (∃ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) ≠ 0) →
        ∀ x : Fin n → Bool,
          (f (Function.update (Function.update x i false) j false) -
              s * f (Function.update (Function.update x i true) j true) ≠ 0 ↔
            ∀ a, a ≠ i → a ≠ j → x a = x (σ a)))
    (hF0 : f (fun _ => false) ≠ 0) (u v : Fin n) (huv : u ≠ v)
    (hE : f (Function.update (Function.update (fun _ : Fin n => false) u true) v true) ≠ 0) :
    (∀ p q r : Fin n, p ≠ q → p ≠ r → q ≠ r →
      f (Function.update (Function.update (fun _ : Fin n => false) p true) q true) ≠ 0 →
      f (Function.update (Function.update (fun _ : Fin n => false) p true) r true) ≠ 0 → False) ∧
    (∀ p q : Fin n,
      f (Function.update (Function.update (fun _ : Fin n => false) p true) q true) ≠ 0 →
      ∀ z : Fin n → Bool, f z ≠ 0 → z p = z q) ∧
    (∀ w : Fin n, ∃ t : Fin n, t ≠ w ∧
      f (Function.update (Function.update (fun _ : Fin n => false) w true) t true) ≠ 0) := by
  have hM : HM f Φ := hmatch
  have hn5 : 5 ≤ n := by omega
  exact ⟨fun p q r hpq hpr hqr hq hr =>
      wmatch f Φ s₁ s₂ s₃ h₁ h₂ h₃ h12 h23 h13 hM hF0 hn5 p q r hpq hpr hqr hq hr,
    fun p q hW => weq f Φ s₁ s₂ s₃ h₁ h₂ h₃ h12 h23 h13 hM hF0 hn5 p q hW,
    perfect f Φ s₁ s₂ s₃ h₁ h₂ h₃ h12 h23 h13 hM hF0 hn u v huv hE⟩
