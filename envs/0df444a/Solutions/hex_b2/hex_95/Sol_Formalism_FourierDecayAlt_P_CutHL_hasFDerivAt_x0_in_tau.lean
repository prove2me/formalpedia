-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHL.hasFDerivAt_x0_in_tau
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:59:17.650707+00:00
-- url     : https://prove2.me/submissions/c2528a15-d1e8-4b15-ade0-bc12c1ec57b1

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
import Theorems.hex_f8.hex_6b.Thm_Formalism_FourierDecayAlt_P_CutHL_x0_mul_torus_element
import Theorems.hex_a9.hex_e3.Thm_Formalism_FourierDecayAlt_P_CutHL_x0_sub_tau_formula
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r j : ℕ}
theorem solution (hj : j + 1 ≤ r) {Z : Matrix (Fin j) (Fin j) ℂ} (hZ : Z.det ≠ 0) {τ : ℂ} (hτ : τ ≠ 0)
    (γ : B.Mat k (r - (j + 1))) (s : ℂ) :
    ∃ L : ℂ →L[ℝ] B.Mat k r, HasFDerivAt (fun τ' : ℂ => x0 k r j hj Z τ' γ) L τ ∧
      L (s * τ) = x0 k r j hj Z τ γ * hM k r j hj (Fin.last j) (Fin.last j) s := by
  have hc : HasFDerivAt (⇑Complex.conjCLE) (Complex.conjCLE : ℂ →L[ℝ] ℂ) τ := Complex.conjCLE.hasFDerivAt
  have hτc : Complex.conjCLE τ ≠ 0 := by simpa using hτ
  have hi0 : HasFDerivAt (fun y : ℂ => y⁻¹)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-((Complex.conjCLE τ) ^ 2)⁻¹)) (Complex.conjCLE τ) :=
    hasFDerivAt_inv hτc
  have hi := (hi0.restrictScalars ℝ).comp τ hc
  have h1 := ((hasFDerivAt_id (𝕜 := ℝ) τ).sub_const τ).smul_const (M1 k r j hj)
  have h2 := (hi.sub_const ((star τ)⁻¹)).smul_const (M2 k r j hj)
  have h3 := (h1.add h2).const_add (x0 k r j hj Z τ γ)
  refine ⟨_, h3.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [isOpen_ne.mem_nhds hτ] with τ' hτ'
    rw [x0_sub_tau_formula hj hZ hτ hτ' γ]
    simp [Complex.conjCLE_apply, Complex.star_def, add_assoc]
  · rw [x0_mul_torus_element hj hZ hτ γ s]
    change (s * τ) • M1 k r j hj + ((starRingEnd ℂ (s * τ)) * (-((starRingEnd ℂ τ) ^ 2)⁻¹)) • M2 k r j hj = _
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    rw [map_mul]
    simp only [Complex.star_def]
    have : (starRingEnd ℂ) τ ≠ 0 := by simpa using hτ
    field_simp
