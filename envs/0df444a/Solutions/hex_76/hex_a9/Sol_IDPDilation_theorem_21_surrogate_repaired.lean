-- Prove2me | solution 1 for IDPDilation.theorem_21_surrogate_repaired
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:23.112656+00:00
-- url     : https://prove2.me/submissions/b4c94f3b-6d05-46c0-b0fa-487e48345402

import Mathlib
import Theorems.hex_fc.hex_17.Thm_IDPDilation_theorem_21_strong_duality

open Matrix

lemma sr_wd {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR c : Fin nR → ℝ)
    (y : Fin k → ℝ) (x : Fin nR → ℝ) (hX : X.mulVec x = bR) (hY : Y.mulVec x = y)
    (h0 : 0 ≤ x) (hu : x ≤ uR) (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ)
    (hzu : zu ≤ 0) (hP : X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c) :
    bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu ≤ c ⬝ᵥ x := by
  have e1 : bR ⬝ᵥ zX = x ⬝ᵥ X.transpose.mulVec zX := by
    rw [← hX, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec,
      dotProduct_comm]
  have e2 : y ⬝ᵥ zY = x ⬝ᵥ Y.transpose.mulVec zY := by
    rw [← hY, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec,
      dotProduct_comm]
  rw [e1, e2]
  have key : x ⬝ᵥ X.transpose.mulVec zX + x ⬝ᵥ Y.transpose.mulVec zY + uR ⬝ᵥ zu =
      x ⬝ᵥ (X.transpose.mulVec zX + Y.transpose.mulVec zY + zu) + (uR - x) ⬝ᵥ zu := by
    simp only [dotProduct_add, sub_dotProduct]
    ring
  rw [key]
  have t1 : x ⬝ᵥ (X.transpose.mulVec zX + Y.transpose.mulVec zY + zu) ≤ x ⬝ᵥ c := by
    unfold dotProduct
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hP j) (h0 j)
  have t2 : (uR - x) ⬝ᵥ zu ≤ 0 := by
    unfold dotProduct
    apply Finset.sum_nonpos
    intro j _
    have a := hu j
    have b := hzu j
    simp only [Pi.sub_apply, Pi.zero_apply] at a b ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) b
  rw [dotProduct_comm c x]
  linarith

theorem solution {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR c : Fin nR → ℝ) (y : Fin k → ℝ)
    (α β : ℝ) (hβ : 0 ≤ β)
    (hfeas : ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR)
    (hopt : ∃ (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
      zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c ∧
      (∀ i, |zX i| ≤ α) ∧ (∀ i, |zY i| ≤ α) ∧ (∀ i, |zu i| ≤ α) ∧
      ∀ (zX' : Fin mR → ℝ) (zY' : Fin k → ℝ) (zu' : Fin nR → ℝ), zu' ≤ 0 →
        X.transpose.mulVec zX' + Y.transpose.mulVec zY' + zu' ≤ c →
        bR ⬝ᵥ zX' + y ⬝ᵥ zY' + uR ⬝ᵥ zu' ≤ bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu) :
    sInf {v : EReal | ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR ∧
        v = ((c ⬝ᵥ x : ℝ) : EReal)} =
      ((max (sSup ((fun z : (Fin mR → ℝ) × (Fin k → ℝ) × (Fin nR → ℝ) =>
          bR ⬝ᵥ z.1 + y ⬝ᵥ z.2.1 + uR ⬝ᵥ z.2.2) ''
          {z | z.2.2 ≤ 0 ∧ X.transpose.mulVec z.1 + Y.transpose.mulVec z.2.1 + z.2.2 ≤ c ∧
            (∀ i, |z.1 i| ≤ α) ∧ (∀ i, |z.2.1 i| ≤ α) ∧ (∀ i, |z.2.2 i| ≤ α)}))
        (β * sSup ((fun z : (Fin mR → ℝ) × (Fin k → ℝ) × (Fin nR → ℝ) =>
          bR ⬝ᵥ z.1 + y ⬝ᵥ z.2.1 + uR ⬝ᵥ z.2.2) ''
          {z | z.2.2 ≤ 0 ∧ X.transpose.mulVec z.1 + Y.transpose.mulVec z.2.1 + z.2.2 ≤ 0 ∧
            (∀ i, |z.1 i| ≤ 1) ∧ (∀ i, |z.2.1 i| ≤ 1) ∧ (∀ i, |z.2.2 i| ≤ 1)}) +
          ∑ j, min (c j) 0 * uR j) : ℝ) : EReal) := by
  obtain ⟨zX, zY, zu, hzu, hP, hbX, hbY, hbu, hmax⟩ := hopt
  obtain ⟨x, zX', zY', zu', ⟨hX, hY, h0, hu⟩, ⟨hzu', hP'⟩, hval, hxopt, -⟩ :=
    IDPDilation.theorem_21_strong_duality X Y bR uR c y hfeas ⟨zX, zY, zu, hzu, hP⟩
  -- dual value of the bounded optimum equals c x
  have hz : bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu = c ⬝ᵥ x := by
    apply le_antisymm (sr_wd X Y bR uR c y x hX hY h0 hu zX zY zu hzu hP)
    rw [hval]; exact hmax zX' zY' zu' hzu' hP'
  -- first term
  have hS1 : sSup ((fun z : (Fin mR → ℝ) × (Fin k → ℝ) × (Fin nR → ℝ) =>
          bR ⬝ᵥ z.1 + y ⬝ᵥ z.2.1 + uR ⬝ᵥ z.2.2) ''
          {z | z.2.2 ≤ 0 ∧ X.transpose.mulVec z.1 + Y.transpose.mulVec z.2.1 + z.2.2 ≤ c ∧
            (∀ i, |z.1 i| ≤ α) ∧ (∀ i, |z.2.1 i| ≤ α) ∧ (∀ i, |z.2.2 i| ≤ α)}) = c ⬝ᵥ x := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨(zX, zY, zu), ⟨hzu, hP, hbX, hbY, hbu⟩, hz⟩, ?_⟩
    rintro _ ⟨w, ⟨hw1, hw2, -, -, -⟩, rfl⟩
    exact sr_wd X Y bR uR c y x hX hY h0 hu w.1 w.2.1 w.2.2 hw1 hw2
  -- recession term
  have hR : sSup ((fun z : (Fin mR → ℝ) × (Fin k → ℝ) × (Fin nR → ℝ) =>
          bR ⬝ᵥ z.1 + y ⬝ᵥ z.2.1 + uR ⬝ᵥ z.2.2) ''
          {z | z.2.2 ≤ 0 ∧ X.transpose.mulVec z.1 + Y.transpose.mulVec z.2.1 + z.2.2 ≤ 0 ∧
            (∀ i, |z.1 i| ≤ 1) ∧ (∀ i, |z.2.1 i| ≤ 1) ∧ (∀ i, |z.2.2 i| ≤ 1)}) = 0 := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨(0, 0, 0), ⟨le_rfl, by simp, by simp, by simp, by simp⟩, by simp⟩, ?_⟩
    rintro _ ⟨w, ⟨hw1, hw2, -, -, -⟩, rfl⟩
    have := sr_wd X Y bR uR 0 y x hX hY h0 hu w.1 w.2.1 w.2.2 hw1 hw2
    simpa using this
  -- lower bound
  have hL : ∑ j, min (c j) 0 * uR j ≤ c ⬝ᵥ x := by
    unfold dotProduct
    apply Finset.sum_le_sum
    intro j _
    have a : 0 ≤ x j := h0 j
    have b : x j ≤ uR j := hu j
    rcases le_total (c j) 0 with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  rw [hS1, hR, mul_zero, zero_add, max_eq_left hL]
  -- the primal infimum
  apply IsLeast.csInf_eq
  refine ⟨⟨x, hX, hY, h0, hu, rfl⟩, ?_⟩
  rintro _ ⟨x', h1, h2, h3, h4, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hxopt x' h1 h2 h3 h4)
