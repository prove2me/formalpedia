-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_8_2_two_copy_gadget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:52:39.848066+00:00
-- url     : https://prove2.me/submissions/0c64a714-1cbc-433e-b57b-26adfa0eda50

import Mathlib

set_option autoImplicit false

open Finset

/-- The forced chain of values along the two alternating components. -/
theorem F82G_chain (L : ℕ) (A Bq : ℕ → Bool) (f0 : Bool)
    (h0 : Bq 0 = f0) (hA : ∀ n, 1 ≤ n → n ≤ L → A n = Bq (n - 1))
    (hBq : ∀ n, 2 ≤ n → n ≤ L → Bq n = A (n - 1)) (hL : A L = !Bq L) :
    ∀ n, n ≤ L → (1 ≤ n → A n = (f0 ^^ decide (n % 2 = 0))) ∧
      Bq n = (f0 ^^ decide (n % 2 = 1)) := by
  -- forward chain
  have F : ∀ n, n ≤ L → (n % 2 = 1 → A n = f0) ∧ (n % 2 = 0 → Bq n = f0) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by omega, fun _ => h0⟩
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      refine ⟨fun hodd => ?_, fun hev => ?_⟩
      · rw [hA (n + 1) (by omega) hn]
        simp only [Nat.add_sub_cancel]
        exact ih'.2 (by omega)
      · rw [hBq (n + 1) (by omega) hn]
        simp only [Nat.add_sub_cancel]
        exact ih'.1 (by omega)
  -- backward chain
  have G : ∀ j, j + 1 ≤ L → ((L - j) % 2 = 0 → A (L - j) = !f0) ∧
      ((L - j) % 2 = 1 → Bq (L - j) = !f0) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have FL := F L le_rfl
      refine ⟨fun hev => ?_, fun hodd => ?_⟩
      · rw [hL, FL.2 hev]
      · have := FL.1 hodd
        rw [hL] at this
        rw [← this]; simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have e : L - j = (L - (j + 1)) + 1 := by omega
      refine ⟨fun hev => ?_, fun hodd => ?_⟩
      · have h1 := ih'.2 (by omega)
        rw [hBq (L - j) (by omega) (by omega)] at h1
        rw [e] at h1
        simpa using h1
      · have h1 := ih'.1 (by omega)
        rw [hA (L - j) (by omega) (by omega)] at h1
        rw [e] at h1
        simpa using h1
  intro n hn
  refine ⟨fun h1 => ?_, ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have := (G (L - n) (by omega)).1
      rw [show L - (L - n) = n by omega] at this
      rw [this h]; simp [h]
    · rw [(F n hn).1 h]; simp [h]
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [(F n hn).2 h]; simp [h]
    · by_cases hn0 : n = 0
      · omega
      have := (G (L - n) (by omega)).2
      rw [show L - (L - n) = n by omega] at this
      rw [this h]; simp [h]

theorem solution (m : ℕ) (a b lam : ℂ) (B : Fin (m + 3) → Bool → Bool → ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hlam : lam ≠ 0)
    (hB0 : ∀ k α, B k α α = 0) (hB1 : ∀ k α, B k α (!α) ≠ 0)
    (M : (Fin (m + 3) × Bool → Bool) → ℂ)
    (hM : ∀ x, M x = a * (if x = (fun _ => false) then 1 else 0) +
      b * (if x = (fun _ => true) then 1 else 0) + lam * ∏ k, B k (x (k, false)) (x (k, true))) :
    ∃ c : Bool → Bool → ℂ, (∀ e f, c e f ≠ 0) ∧
      ∀ e0 e1 f0 f1 : Bool,
        (∑ x1 : Fin (m + 3) × Bool → Bool, ∑ x2 : Fin (m + 3) × Bool → Bool,
          if x1 (0, false) = e0 ∧ x1 (0, true) = e1 ∧ x2 (0, false) = f0 ∧ x2 (1, false) = f1 ∧
            (∀ r s : Fin (m + 3) × Bool, r ≠ (0, false) → r ≠ (0, true) →
              ((r.2 = false ∧ s.2 = true ∧ r.1.val = s.1.val + 1) ∨
               (r.2 = true ∧ s.2 = false ∧ s.1.val = r.1.val + 1) ∨
               (r = (Fin.last (m + 2), true) ∧ s = r)) → x2 s ≠ x1 r)
          then M x1 * M x2 else 0) =
        (if e0 = false ∧ e1 = false ∧ f0 = true ∧ f1 = true then a * b else 0) +
        (if e0 = true ∧ e1 = true ∧ f0 = false ∧ f1 = false then a * b else 0) +
        (if e1 = !e0 ∧ f1 = !f0 then c e0 f0 else 0) := by
  classical
  have ne_not : ∀ x y : Bool, x ≠ y → x = !y := by decide
  have hpar0 : ∀ n : ℕ, decide ((n + 1) % 2 = 0) = decide (n % 2 = 1) := by
    intro n; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]
  have hpar1 : ∀ n : ℕ, decide ((n + 1) % 2 = 1) = decide (n % 2 = 0) := by
    intro n; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]
  -- the forced central strings
  let x1s : Bool → Bool → (Fin (m + 3) × Bool → Bool) := fun e0 f0 v =>
    if v.1.val = 0 then (e0 ^^ v.2) else (f0 ^^ v.2 ^^ decide (v.1.val % 2 = 0))
  let x2s : Bool → (Fin (m + 3) × Bool → Bool) := fun f0 v =>
    f0 ^^ v.2 ^^ decide (v.1.val % 2 = 1)
  have hne01 : (fun _ : Fin (m + 3) × Bool => true) ≠ (fun _ => false) := by
    intro h; simpa using congrFun h (0, false)
  have hM0 : M (fun _ => false) = a := by
    rw [hM, Finset.prod_eq_zero (mem_univ 0) (hB0 0 false), if_pos rfl, if_neg hne01.symm]; ring
  have hM1 : M (fun _ => true) = b := by
    rw [hM, Finset.prod_eq_zero (mem_univ 0) (hB0 0 true), if_neg hne01, if_pos rfl]; ring
  have hMQ : ∀ x : Fin (m + 3) × Bool → Bool, (∀ k, x (k, true) = !x (k, false)) →
      M x ≠ 0 := by
    intro x hx
    have h1 : x ≠ fun _ => false := by
      intro h; have := hx 0; rw [h] at this; simp at this
    have h2 : x ≠ fun _ => true := by
      intro h; have := hx 0; rw [h] at this; simp at this
    rw [hM]; simp only [h1, h2, if_false, mul_zero, zero_add]
    refine mul_ne_zero hlam (Finset.prod_ne_zero_iff.mpr fun k _ => ?_)
    rw [hx k]; exact hB1 k _
  have hMsupp : ∀ x : Fin (m + 3) × Bool → Bool, M x ≠ 0 →
      x = (fun _ => false) ∨ x = (fun _ => true) ∨ ∀ k, x (k, true) = !x (k, false) := by
    intro x hx
    by_cases h1 : x = fun _ => false
    · exact Or.inl h1
    by_cases h2 : x = fun _ => true
    · exact Or.inr (Or.inl h2)
    right; right
    rw [hM] at hx; simp only [h1, h2, if_false, mul_zero, zero_add] at hx
    have hp := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx)
    intro k
    apply ne_not
    intro heq
    exact hp k (mem_univ _) (by rw [heq]; exact hB0 k _)
  have hx1s_anti : ∀ e0 f0, ∀ k, x1s e0 f0 (k, true) = !x1s e0 f0 (k, false) := by
    intro e0 f0 k
    simp only [x1s]
    split_ifs <;> cases e0 <;> cases f0 <;> simp
  have hx2s_anti : ∀ f0, ∀ k, x2s f0 (k, true) = !x2s f0 (k, false) := by
    intro f0 k; simp only [x2s]; cases f0 <;> simp
  refine ⟨fun e0 f0 => M (x1s e0 f0) * M (x2s f0),
    fun e f => mul_ne_zero (hMQ _ (hx1s_anti e f)) (hMQ _ (hx2s_anti f)), ?_⟩
  intro e0 e1 f0 f1
  -- the edge condition
  set C : (Fin (m + 3) × Bool → Bool) → (Fin (m + 3) × Bool → Bool) → Prop := fun x1 x2 =>
    ∀ r s : Fin (m + 3) × Bool, r ≠ (0, false) → r ≠ (0, true) →
      ((r.2 = false ∧ s.2 = true ∧ r.1.val = s.1.val + 1) ∨
       (r.2 = true ∧ s.2 = false ∧ s.1.val = r.1.val + 1) ∨
       (r = (Fin.last (m + 2), true) ∧ s = r)) → x2 s ≠ x1 r with hCdef
  -- derived relations
  have R1 : ∀ x1 x2, C x1 x2 → ∀ (k : ℕ) (hk : k + 1 < m + 3),
      x2 (⟨k, by omega⟩, true) ≠ x1 (⟨k + 1, hk⟩, false) := by
    intro x1 x2 hC k hk
    apply hC
    · intro h; simp [Prod.ext_iff, Fin.ext_iff] at h
    · intro h; simp [Prod.ext_iff] at h
    · left; exact ⟨rfl, rfl, rfl⟩
  have R2 : ∀ x1 x2, C x1 x2 → ∀ (k : ℕ) (hk : k + 1 < m + 3), 1 ≤ k →
      x2 (⟨k + 1, hk⟩, false) ≠ x1 (⟨k, by omega⟩, true) := by
    intro x1 x2 hC k hk hk1
    apply hC
    · intro h; simp [Prod.ext_iff] at h
    · intro h; simp [Prod.ext_iff, Fin.ext_iff] at h; omega
    · right; left; exact ⟨rfl, rfl, rfl⟩
  have R3 : ∀ x1 x2, C x1 x2 → x2 (Fin.last (m + 2), true) ≠ x1 (Fin.last (m + 2), true) := by
    intro x1 x2 hC
    apply hC
    · intro h; simp [Prod.ext_iff] at h
    · intro h; simp [Prod.ext_iff, Fin.ext_iff] at h
    · right; right; exact ⟨rfl, rfl⟩
  have hCs : ∀ e0 f0, C (x1s e0 f0) (x2s f0) := by
    intro e0 f0 r s hr0 hr1 hE
    obtain ⟨⟨k, hk⟩, β⟩ := r
    obtain ⟨⟨j, hj⟩, γ⟩ := s
    simp only at hE
    rcases hE with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · subst h1 h2 h3
      simp only [x1s, x2s, show j + 1 ≠ 0 by omega, if_false, hpar0]
      cases f0 <;> simp
    · subst h1 h2 h3
      have hk0 : k ≠ 0 := by
        intro h; subst h; exact hr1 rfl
      simp only [x1s, x2s, hk0, if_false, hpar1]
      cases f0 <;> simp
    · simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_last] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      simp only [x1s, x2s, show m + 2 ≠ 0 by omega, if_false]
      rcases Nat.mod_two_eq_zero_or_one (m + 2) with h | h <;> simp [h] <;> cases f0 <;> simp
  -- support of the summand
  set S : Finset ((Fin (m + 3) × Bool → Bool) × (Fin (m + 3) × Bool → Bool)) :=
    {((fun _ => false), (fun _ => true)), ((fun _ => true), (fun _ => false)),
      (x1s e0 f0, x2s f0)} with hS
  have hsupp : ∀ x1 x2 : Fin (m + 3) × Bool → Bool,
      (if x1 (0, false) = e0 ∧ x1 (0, true) = e1 ∧ x2 (0, false) = f0 ∧ x2 (1, false) = f1 ∧
        C x1 x2 then M x1 * M x2 else 0) ≠ 0 → (x1, x2) ∈ S := by
    intro x1 x2 hne
    split_ifs at hne with hcond
    · obtain ⟨hb0, hb1, hb2, hb3, hC⟩ := hcond
      have hm1 := left_ne_zero_of_mul hne
      have hm2 := right_ne_zero_of_mul hne
      have i1 : (⟨0 + 1, by omega⟩ : Fin (m + 3)) = 1 := Fin.ext (by simp)
      have i0 : (⟨0, by omega⟩ : Fin (m + 3)) = 0 := rfl
      have i2 : (⟨1 + 1, by omega⟩ : Fin (m + 3)) = 2 := by
        ext; simp; exact (Nat.mod_eq_of_lt (by omega)).symm
      have i1' : (⟨1, by omega⟩ : Fin (m + 3)) = 1 := Fin.ext (by simp)
      have r10 := R1 x1 x2 hC 0 (by omega)
      rw [i1, i0] at r10
      have r21 := R2 x1 x2 hC 1 (by omega) le_rfl
      rw [i2, i1'] at r21
      rcases hMsupp x1 hm1 with h1 | h1 | h1 <;> rcases hMsupp x2 hm2 with h2 | h2 | h2
      · subst h1 h2; simp at r10
      · subst h1 h2; simp [hS]
      · -- const false, central
        exfalso
        have a1 := h2 (Fin.last (m + 2))
        have a2 := R3 x1 x2 hC
        have a3 := R2 x1 x2 hC (m + 1) (by omega) (by omega)
        subst h1
        have e : (⟨m + 1 + 1, by omega⟩ : Fin (m + 3)) = Fin.last (m + 2) := rfl
        rw [e] at a3
        revert a1 a2 a3
        cases x2 (Fin.last (m + 2), false) <;> cases x2 (Fin.last (m + 2), true) <;> simp
      · subst h1 h2; simp [hS]
      · subst h1 h2; simp at r10
      · exfalso
        have a1 := h2 (Fin.last (m + 2))
        have a2 := R3 x1 x2 hC
        have a3 := R2 x1 x2 hC (m + 1) (by omega) (by omega)
        subst h1
        have e : (⟨m + 1 + 1, by omega⟩ : Fin (m + 3)) = Fin.last (m + 2) := rfl
        rw [e] at a3
        revert a1 a2 a3
        cases x2 (Fin.last (m + 2), false) <;> cases x2 (Fin.last (m + 2), true) <;> simp
      · exfalso
        have a1 := h1 1
        subst h2
        revert a1 r10 r21
        cases x1 (1, false) <;> cases x1 (1, true) <;> simp
      · exfalso
        have a1 := h1 1
        subst h2
        revert a1 r10 r21
        cases x1 (1, false) <;> cases x1 (1, true) <;> simp
      · -- both central: forced
        let A : ℕ → Bool := fun n => if h : n < m + 3 then x1 (⟨n, h⟩, false) else false
        let Bq : ℕ → Bool := fun n => if h : n < m + 3 then x2 (⟨n, h⟩, false) else false
        have hch := F82G_chain (m + 2) A Bq f0
          (by simp only [Bq, show 0 < m + 3 by omega, dif_pos]; exact hb2)
          (by
            intro n hn1 hnL
            have := R1 x1 x2 hC (n - 1) (by omega)
            simp only [show n - 1 + 1 = n by omega] at this
            rw [h2] at this
            simp only [A, Bq, show n < m + 3 by omega, show n - 1 < m + 3 by omega, dif_pos]
            revert this
            cases x1 (⟨n, by omega⟩, false) <;> cases x2 (⟨n - 1, by omega⟩, false) <;> simp)
          (by
            intro n hn2 hnL
            have := R2 x1 x2 hC (n - 1) (by omega) (by omega)
            simp only [show n - 1 + 1 = n by omega] at this
            rw [h1] at this
            simp only [A, Bq, show n < m + 3 by omega, show n - 1 < m + 3 by omega, dif_pos]
            revert this
            cases x2 (⟨n, by omega⟩, false) <;> cases x1 (⟨n - 1, by omega⟩, false) <;> simp)
          (by
            have := R3 x1 x2 hC
            rw [h1, h2] at this
            simp only [A, Bq, show m + 2 < m + 3 by omega, dif_pos]
            have e : (⟨m + 2, by omega⟩ : Fin (m + 3)) = Fin.last (m + 2) := rfl
            rw [e]
            revert this
            cases x1 (Fin.last (m + 2), false) <;> cases x2 (Fin.last (m + 2), false) <;> simp)
        have hx1 : x1 = x1s e0 f0 := by
          funext v
          obtain ⟨⟨k, hk⟩, β⟩ := v
          have base : x1 (⟨k, hk⟩, false) = x1s e0 f0 (⟨k, hk⟩, false) := by
            by_cases hk0 : k = 0
            · subst hk0; simp only [x1s, if_true]; simpa using hb0
            · have := (hch k (by omega)).1 (by omega)
              simp only [A, hk, dif_pos] at this
              simp only [x1s, hk0, if_false, this]
              cases f0 <;> simp
          cases β
          · exact base
          · rw [h1, hx1s_anti, base]
        have hx2 : x2 = x2s f0 := by
          funext v
          obtain ⟨⟨k, hk⟩, β⟩ := v
          have base : x2 (⟨k, hk⟩, false) = x2s f0 (⟨k, hk⟩, false) := by
            have := (hch k (by omega)).2
            simp only [Bq, hk, dif_pos] at this
            simp only [x2s, this]
            cases f0 <;> simp
          cases β
          · exact base
          · rw [h2, hx2s_anti, base]
        subst hx1 hx2
        simp [hS]
    · exact absurd rfl hne
  rw [← Finset.sum_product' (s := univ) (t := univ)
    (f := fun x1 x2 => if x1 (0, false) = e0 ∧ x1 (0, true) = e1 ∧ x2 (0, false) = f0 ∧
      x2 (1, false) = f1 ∧ C x1 x2 then M x1 * M x2 else 0)]
  rw [Finset.univ_product_univ]
  rw [← Finset.sum_subset (subset_univ S) (fun p _ hp => by
    by_contra hne; exact hp (hsupp p.1 p.2 hne))]
  have hnc : ∀ c : Bool, x1s e0 f0 ≠ fun _ => c := by
    intro c h
    have h0 := congrFun h (0, false)
    have h1 := congrFun h (0, true)
    simp only [x1s, Fin.val_zero, if_true] at h0 h1
    rw [← h1] at h0; cases e0 <;> simp at h0
  have hd1 : ((fun _ => false), (fun _ => true)) ∉
      ({((fun _ => true), (fun _ => false)), (x1s e0 f0, x2s f0)} :
        Finset ((Fin (m + 3) × Bool → Bool) × (Fin (m + 3) × Bool → Bool))) := by
    simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]
    exact ⟨fun h => hne01 h.1.symm, fun h => hnc false h.1.symm⟩
  have hd2 : ((fun _ => true), (fun _ => false)) ∉
      ({(x1s e0 f0, x2s f0)} :
        Finset ((Fin (m + 3) × Bool → Bool) × (Fin (m + 3) × Bool → Bool))) := by
    simp only [mem_singleton, Prod.ext_iff, not_and]
    exact fun h => absurd h.symm (hnc true)
  rw [hS, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_singleton]
  have hC01 : C (fun _ => false) (fun _ => true) := by
    intro r s _ _ _; simp
  have hC10 : C (fun _ => true) (fun _ => false) := by
    intro r s _ _ _; simp
  simp only [hC01, hC10, hCs, and_true, hM0, hM1]
  have v1 : x1s e0 f0 (0, false) = e0 := by simp [x1s]
  have v2 : x1s e0 f0 (0, true) = !e0 := by simp [x1s]
  have v3 : x2s f0 (0, false) = f0 := by simp [x2s]
  have v4 : x2s f0 (1, false) = !f0 := by simp [x2s]
  rw [v1, v2, v3, v4]
  cases e0 <;> cases e1 <;> cases f0 <;> cases f1 <;> simp [mul_comm]
