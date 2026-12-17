-- Prove2me | solution 1 for IntersubjGPT.proposition_S_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:23:18.7987+00:00
-- url     : https://prove2.me/submissions/5ccc755a-5166-463c-9029-70e98d40b586

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

open IntersubjGPT Finset

/-- A coupling of `λ` with itself with the least possible diagonal mass
`max (2 λ_{x₀} − 1, 0)`, `λ_{x₀}` the largest weight. -/
private lemma coupling {X : Type*} [Fintype X] [DecidableEq X] (lam : X → ℝ)
    (hlam0 : ∀ x, 0 ≤ lam x) (hlam1 : ∑ x, lam x = 1) (x₀ : X) (hmax : ∀ x, lam x ≤ lam x₀) :
    ∃ c : X × X → ℝ, (∀ p, 0 ≤ c p) ∧ (∀ x, ∑ y, c (x, y) = lam x) ∧
      (∀ y, ∑ x, c (x, y) = lam y) ∧ ∑ x, c (x, x) = max (2 * lam x₀ - 1) 0 := by
  rcases le_or_gt (1 / 2) (lam x₀) with hbig | hsmall
  · -- one dominant weight
    set c : X × X → ℝ := fun p =>
      if p.1 = x₀ then (if p.2 = x₀ then 2 * lam x₀ - 1 else lam p.2)
      else (if p.2 = x₀ then lam p.1 else 0) with hc
    have hsymm : ∀ x y, c (x, y) = c (y, x) := by
      intro x y
      simp only [hc]
      by_cases hx : x = x₀ <;> by_cases hy : y = x₀ <;> simp [hx, hy]
    have hrow : ∀ x, ∑ y, c (x, y) = lam x := by
      intro x
      by_cases hx : x = x₀
      · subst hx
        have : ∀ y, c (x, y) = lam y + (if y = x then lam x - 1 else 0) := by
          intro y; simp only [hc]; by_cases hy : y = x <;> simp [hy]; ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, hlam1, Finset.sum_ite_eq']
        simp
      · have : ∀ y, c (x, y) = if y = x₀ then lam x else 0 := by
          intro y; simp only [hc, hx, if_false]
        simp_rw [this]
        rw [Finset.sum_ite_eq']
        simp
    refine ⟨c, ?_, hrow, ?_, ?_⟩
    · intro p
      simp only [hc]
      split_ifs <;> first | exact hlam0 _ | linarith | exact le_rfl
    · intro y
      simp_rw [hsymm _ y]
      exact hrow y
    · have : ∀ x, c (x, x) = if x = x₀ then 2 * lam x₀ - 1 else 0 := by
        intro x; simp only [hc]; by_cases hx : x = x₀ <;> simp [hx]
      simp_rw [this]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      rw [max_eq_left (by linarith)]
  · -- all weights below 1/2: a coupling with empty diagonal
    have hlt : ∀ x, lam x < 1 / 2 := fun x => lt_of_le_of_lt (hmax x) hsmall
    have hpos : ∀ x, 0 < 1 - 2 * lam x := fun x => by linarith [hlt x]
    set K : ℝ := ∑ y, lam y / (1 - 2 * lam y) with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg (fun y _ => div_nonneg (hlam0 y) (hpos y).le)
    set a : X → ℝ := fun x => 1 / ((1 + K) * (1 - 2 * lam x)) with ha
    have ha0 : ∀ x, 0 ≤ a x := fun x => by
      simp only [ha]; apply div_nonneg zero_le_one; exact mul_nonneg (by linarith) (hpos x).le
    have hA : ∑ y, lam y * a y = K / (1 + K) := by
      have h1 : (1 + K) ≠ 0 := by linarith
      have hterm : ∀ y, lam y * a y = (1 / (1 + K)) * (lam y / (1 - 2 * lam y)) := by
        intro y
        have h2 := (hpos y).ne'
        simp only [ha]
        field_simp
      simp_rw [hterm]
      rw [← Finset.mul_sum, ← hK]
      field_simp
    set c : X × X → ℝ := fun p => if p.1 = p.2 then 0 else lam p.1 * lam p.2 * (a p.1 + a p.2)
      with hc
    have hsymm : ∀ x y, c (x, y) = c (y, x) := by
      intro x y
      simp only [hc]
      by_cases h : x = y
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
    have hrow : ∀ x, ∑ y, c (x, y) = lam x := by
      intro x
      have : ∀ y, c (x, y) = lam x * lam y * (a x + a y) -
          (if y = x then lam x * lam x * (a x + a x) else 0) := by
        intro y
        simp only [hc]
        by_cases h : x = y
        · subst h; simp
        · rw [if_neg h, if_neg (Ne.symm h)]; ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      have e : ∑ y, lam x * lam y * (a x + a y) =
          lam x * a x * (∑ y, lam y) + lam x * (∑ y, lam y * a y) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        ring
      rw [e, hlam1, hA]
      have h1 : (1 + K) ≠ 0 := by linarith
      have h2 := (hpos x).ne'
      have h2' : 1 - lam x * 2 ≠ 0 := by have := hpos x; intro h; linarith
      simp only [ha]
      field_simp
      ring
    refine ⟨c, ?_, hrow, ?_, ?_⟩
    · intro p
      simp only [hc]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (hlam0 _) (hlam0 _)) (add_nonneg (ha0 _) (ha0 _))
    · intro y
      simp_rw [hsymm _ y]
      exact hrow y
    · have : ∀ x, c (x, x) = 0 := fun x => by simp [hc]
      simp_rw [this]
      rw [Finset.sum_const_zero, max_eq_right (by linarith)]

private lemma const_mem_effects {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) (c : ℝ)
    (h0 : 0 ≤ c) (h1 : c ≤ 1) : (c • (1 : S → ℝ)) ∈ effects S := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t r θ _ _ _
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    ring
  · intro s; simp [h0]
  · intro s; simp [h1]

/-- The coin-tossing measurement is α-intersubjective iff `α ≤ max (2 max λ − 1) 0`. -/
private lemma coin_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) (hS : S.Nonempty)
    {X : Type*} [Fintype X] (lam : X → ℝ) (hlam0 : ∀ x, 0 ≤ lam x) (hlam1 : ∑ x, lam x = 1)
    (α : ℝ) :
    IsAlphaIntersubjective (effects S) 1 α (coinToss S lam) ↔
      α ≤ max (2 * (⨆ x, lam x) - 1) 0 := by
  classical
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hlam1
  obtain ⟨x₀, hx₀⟩ := exists_eq_ciSup_of_finite (f := lam)
  rw [← hx₀]
  have hmax : ∀ x, lam x ≤ lam x₀ := fun x => hx₀ ▸ le_ciSup (Set.finite_range lam).bddAbove x
  obtain ⟨s₀, hs₀⟩ := hS
  constructor
  · intro hIS
    obtain ⟨c, hc0, hrow, hcol, hdiag⟩ := coupling lam hlam0 hlam1 x₀ hmax
    have hc1 : ∀ p, c p ≤ 1 := by
      intro p
      have h1 : c p ≤ ∑ y, c (p.1, y) :=
        Finset.single_le_sum (f := fun y => c (p.1, y)) (fun y _ => hc0 _) (Finset.mem_univ p.2)
      rw [hrow] at h1
      have h2 : lam p.1 ≤ 1 := by
        have := Finset.single_le_sum (fun y _ => hlam0 y) (Finset.mem_univ p.1)
        linarith
      linarith
    set B : X × X → (S → ℝ) := fun p => c p • (1 : S → ℝ) with hB
    have hBmem : B ∈ JM (effects S) 1 (coinToss S lam) (coinToss S lam) := by
      refine ⟨⟨fun p => const_mem_effects S (c p) (hc0 p) (hc1 p), ?_⟩, ?_, ?_⟩
      · simp only [hB]
        rw [← Finset.sum_smul, Fintype.sum_prod_type]
        simp_rw [hrow]
        rw [hlam1, one_smul]
      · intro x
        simp only [hB, coinToss]
        rw [← Finset.sum_smul, hrow]
      · intro y
        simp only [hB, coinToss]
        rw [← Finset.sum_smul, hcol]
    have h := hIS B hBmem ⟨s₀, hs₀⟩
    simp only [hB, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply] at h
    rw [hdiag] at h
    exact h
  · intro hα B hB s
    obtain ⟨⟨hBeff, _⟩, hBrow, hBcol⟩ := hB
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply]
    have hnn : ∀ p, 0 ≤ B p s := fun p => (hBeff p).2.1 s
    have hrow' : ∀ x, ∑ y, B (x, y) s = lam x := by
      intro x
      have := congrFun (hBrow x) s
      simp only [Finset.sum_apply, coinToss, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one] at this
      exact this
    have hcol' : ∀ y, ∑ x, B (x, y) s = lam y := by
      intro y
      have := congrFun (hBcol y) s
      simp only [Finset.sum_apply, coinToss, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one] at this
      exact this
    -- the diagonal term at x₀ is at least 2 λ_{x₀} − 1
    have hdiag0 : 2 * lam x₀ - 1 ≤ B (x₀, x₀) s := by
      have hsplit : ∑ y, B (x₀, y) s = B (x₀, x₀) s + ∑ y ∈ Finset.univ.erase x₀, B (x₀, y) s :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ x₀)).symm
      have hle : ∑ y ∈ Finset.univ.erase x₀, B (x₀, y) s ≤ ∑ y ∈ Finset.univ.erase x₀, lam y := by
        refine Finset.sum_le_sum (fun y _ => ?_)
        rw [← hcol' y]
        exact Finset.single_le_sum (f := fun x => B (x, y) s) (fun x _ => hnn _)
          (Finset.mem_univ x₀)
      have hsum : ∑ y ∈ Finset.univ.erase x₀, lam y = 1 - lam x₀ := by
        have := (Finset.add_sum_erase _ lam (Finset.mem_univ x₀))
        rw [hlam1] at this
        linarith
      rw [hrow' x₀] at hsplit
      linarith
    have hge : B (x₀, x₀) s ≤ ∑ x, B (x, x) s :=
      Finset.single_le_sum (f := fun x => B (x, x) s) (fun x _ => hnn _) (Finset.mem_univ x₀)
    have hge0 : 0 ≤ ∑ x, B (x, x) s := Finset.sum_nonneg (fun x _ => hnn _)
    calc α ≤ max (2 * lam x₀ - 1) 0 := hα
      _ ≤ ∑ x, B (x, x) s := max_le (by linarith) hge0

/-- Proposition S.3 (p. 11; corrected: nonempty state space). For a nonempty state space, the
coin-tossing measurement `A = (λ_x 1_S)_{x ∈ X}` is α-intersubjective, and also completely
α-intersubjective, if and only if `α ≤ max{2 max_x λ_x − 1, 0}`. -/
theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    (hS : Sys.S.Nonempty) {X : Type*} [Fintype X] (lam : X → ℝ) (hlam0 : ∀ x, 0 ≤ lam x)
    (hlam1 : ∑ x, lam x = 1) (α : ℝ) :
    (IsAlphaIntersubjective (effects Sys.S) 1 α (coinToss Sys.S lam) ↔
        α ≤ max (2 * (⨆ x, lam x) - 1) 0) ∧
      (IsCompletelyAlphaIntersubjective (effects Sys.S) 1 α (coinToss Sys.S lam) ↔
        α ≤ max (2 * (⨆ x, lam x) - 1) 0) := by
  classical
  have hmain := coin_iff Sys.S hS lam hlam0 hlam1 α
  refine ⟨hmain, ?_⟩
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hlam1
  have hbdd : BddAbove (Set.range lam) := (Set.finite_range lam).bddAbove
  constructor
  · -- the relabelling `X ≃ Fin n` is a coarse-graining
    intro hC
    set e := Fintype.equivFin X with he
    set lam' : Fin (Fintype.card X) → ℝ := fun y => lam (e.symm y) with hlam'
    have hmeas : coinToss Sys.S lam' ∈ Meas (effects Sys.S) 1 (Fin (Fintype.card X)) := by
      refine ⟨fun y => ?_, ?_⟩
      · refine const_mem_effects Sys.S _ (hlam0 _) ?_
        have := Finset.single_le_sum (fun x _ => hlam0 x) (Finset.mem_univ (e.symm y))
        linarith
      · simp only [coinToss, hlam']
        rw [← Finset.sum_smul]
        rw [show (∑ y, lam (e.symm y)) = ∑ x, lam x from
          Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
        rw [hlam1, one_smul]
    have hcg : IsCoarseGraining (coinToss Sys.S lam) (coinToss Sys.S lam') := by
      refine ⟨e, fun y => ?_⟩
      have : Finset.univ.filter (fun x => e x = y) = {e.symm y} := by
        ext x; simp [Equiv.eq_symm_apply]
      rw [this, Finset.sum_singleton]
      rfl
    have h1 := hC (Fin (Fintype.card X)) (coinToss Sys.S lam') hmeas hcg
    have hlam'0 : ∀ y, 0 ≤ lam' y := fun y => hlam0 _
    have hlam'1 : ∑ y, lam' y = 1 := by
      rw [show (∑ y, lam' y) = ∑ x, lam x from Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
      exact hlam1
    rw [coin_iff Sys.S hS lam' hlam'0 hlam'1 α] at h1
    have hsup : (⨆ y, lam' y) = ⨆ x, lam x := by
      simp only [hlam']
      exact e.symm.iSup_comp (g := lam)
    rwa [hsup] at h1
  · -- every coarse-graining is a coin toss with a larger maximal weight
    intro hα Y _ _ B hB hcg
    obtain ⟨π, hπ⟩ := hcg
    set lam' : Y → ℝ := fun y => ∑ x ∈ Finset.univ.filter (fun x => π x = y), lam x with hlam'
    have hBeq : B = coinToss Sys.S lam' := by
      funext y
      rw [← hπ y]
      simp only [coinToss, hlam']
      rw [Finset.sum_smul]
    have hlam'0 : ∀ y, 0 ≤ lam' y := fun y => Finset.sum_nonneg (fun x _ => hlam0 x)
    have hlam'1 : ∑ y, lam' y = 1 := by
      simp only [hlam']
      rw [Finset.sum_fiberwise]
      exact hlam1
    rw [hBeq, coin_iff Sys.S hS lam' hlam'0 hlam'1 α]
    have hY : Nonempty Y := ⟨π (Classical.arbitrary X)⟩
    have hbdd' : BddAbove (Set.range lam') := (Set.finite_range lam').bddAbove
    have hle : (⨆ x, lam x) ≤ ⨆ y, lam' y := by
      apply ciSup_le
      intro x
      refine le_trans ?_ (le_ciSup hbdd' (π x))
      simp only [hlam']
      exact Finset.single_le_sum (fun x' _ => hlam0 x') (by simp)
    calc α ≤ max (2 * (⨆ x, lam x) - 1) 0 := hα
      _ ≤ max (2 * (⨆ y, lam' y) - 1) 0 := max_le_max (by linarith) le_rfl
