-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.vecw_ty_exists
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:47:09.131137+00:00
-- url     : https://prove2.me/submissions/b349a915-68e1-49a6-96a0-e3a4db5ad04f

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section

theorem ty_aux (a a1 b b1 : ℝ) (gap : max a1 b1 + 1/2 ≤ min a b - 1/2)
    (t s : ℕ) (ht : t ≤ ⌊(min a a - 1/2) - (max a1 a1 + 1/2)⌋₊)
    (hs : s ≤ ⌊(min b b - 1/2) - (max b1 b1 + 1/2)⌋₊)
    (heq : (max a1 a1 + 1/2) + (t:ℝ) = (max b1 b1 + 1/2) + (s:ℝ)) :
    ∃ N : ℕ, N ≤ ⌊(min a b - 1/2) - (max a1 b1 + 1/2)⌋₊ ∧
      (max a1 b1 + 1/2) + (N:ℝ) = (max a1 a1 + 1/2) + (t:ℝ) := by
  simp only [max_self, min_self] at ht hs heq ⊢
  have hmin1 : min a b ≤ a := min_le_left _ _
  have hmin2 : min a b ≤ b := min_le_right _ _
  have hm1 : a1 ≤ max a1 b1 := le_max_left _ _
  have hm2 : b1 ≤ max a1 b1 := le_max_right _ _
  have ht' : (t:ℝ) ≤ (a - 1/2) - (a1 + 1/2) := by
    have h0 : 0 ≤ (a - 1/2) - (a1 + 1/2) := by linarith
    exact (Nat.cast_le.mpr ht).trans (Nat.floor_le h0)
  have hs' : (s:ℝ) ≤ (b - 1/2) - (b1 + 1/2) := by
    have h0 : 0 ≤ (b - 1/2) - (b1 + 1/2) := by linarith
    exact (Nat.cast_le.mpr hs).trans (Nat.floor_le h0)
  rcases le_total a1 b1 with hle | hle
  · rw [max_eq_right hle]
    refine ⟨s, Nat.le_floor ?_, by linarith⟩
    rw [max_eq_right hle] at gap
    have := min_le_left a b
    rcases le_total a b with h3 | h3
    · rw [min_eq_left h3]; linarith
    · rw [min_eq_right h3]; linarith
  · rw [max_eq_left hle]
    refine ⟨t, Nat.le_floor ?_, by linarith⟩
    rw [max_eq_left hle] at gap
    rcases le_total a b with h3 | h3
    · rw [min_eq_left h3]; linarith
    · rw [min_eq_right h3]; linarith
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
open Finset
theorem _root_.solution {P : M.Par} (h : P.OK) (τ : M.Ty (parametersUForUPrime P)) (σ : M.Ty (parametersUPrimeForU P))
    (he : ∀ i ∈ Icc 1 (P.k - 1), M.rho (parametersUForUPrime P) τ i = M.rho (parametersUPrimeForU P) σ i) :
    ∃ ρ : M.Ty P, ∀ i ∈ Icc 1 (P.k - 1), M.rho P ρ i = M.rho (parametersUForUPrime P) τ i  := by
  have hr : ∀ (Q : M.Par) (π : M.Ty Q) (j : Fin (Q.k - 1)),
      M.rho Q π ((j : ℕ) + 1) = Q.lo ((j : ℕ) + 1) + (((π j : Fin _) : ℕ) : ℝ) := by
    intro Q π j
    have hj := j.isLt
    unfold M.rho
    rw [dif_pos ⟨by omega, by omega⟩]
    have : (⟨(j : ℕ) + 1 - 1, by omega⟩ : Fin (Q.k - 1)) = j := Fin.ext (by simp)
    rw [this]
  have key : ∀ j : Fin (P.k - 1), ∃ N : ℕ, N ≤ P.wid ((j : ℕ) + 1) ∧
      P.lo ((j : ℕ) + 1) + (N : ℝ) = M.rho (parametersUForUPrime P) τ ((j : ℕ) + 1) := by
    intro j
    have hjk : (j : ℕ) + 1 ∈ Icc 1 (P.k - 1) := by
      have := j.isLt
      simp only [Finset.mem_Icc]; omega
    have heq := he _ hjk
    have hgap := h.gap _ hjk
    rw [hr _ τ j, hr _ σ j] at heq
    have ht := Nat.lt_succ_iff.mp (τ j).isLt
    have hs := Nat.lt_succ_iff.mp (σ j).isLt
    rw [hr _ τ j]
    have := ty_aux (P.u ((j : ℕ) + 1)) (P.u ((j : ℕ) + 1 + 1)) (P.u' ((j : ℕ) + 1)) (P.u' ((j : ℕ) + 1 + 1))
      (by simpa [M.Par.lo, M.Par.hi] using hgap) ((τ j : Fin _) : ℕ) ((σ j : Fin _) : ℕ)
      (by simpa [M.Par.wid, M.Par.lo, M.Par.hi, parametersUForUPrime] using ht)
      (by simpa [M.Par.wid, M.Par.lo, M.Par.hi, parametersUPrimeForU] using hs)
      (by simpa [M.Par.lo, parametersUForUPrime, parametersUPrimeForU] using heq)
    obtain ⟨N, hN1, hN2⟩ := this
    refine ⟨N, ?_, ?_⟩
    · simpa [M.Par.wid, M.Par.lo, M.Par.hi] using hN1
    · simpa [M.Par.lo, parametersUForUPrime] using hN2
  choose N hN1 hN2 using key
  refine ⟨fun j => ⟨N j, Nat.lt_succ_of_le (hN1 j)⟩, ?_⟩
  intro i hi
  have hi' := Finset.mem_Icc.mp hi
  have hj : i - 1 < P.k - 1 := by omega
  have hii : i = ((⟨i - 1, hj⟩ : Fin (P.k - 1)) : ℕ) + 1 := by simp; omega
  rw [hii, hr P _ ⟨i - 1, hj⟩]
  exact hN2 ⟨i - 1, hj⟩

