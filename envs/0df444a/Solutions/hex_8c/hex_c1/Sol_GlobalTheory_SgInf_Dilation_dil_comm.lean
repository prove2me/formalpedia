-- Prove2me | solution 1 for GlobalTheory.SgInf.Dilation.dil_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:38.767033+00:00
-- url     : https://prove2.me/submissions/d31fc06c-8989-4132-a5e5-2cd4f8e8a69d

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_13.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentUpperFacts
import Definitions.hex_b0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootDilationNormalizesContractsUnipotent
import Theorems.hex_08.hex_b2.Thm_GlobalTheory_SgInf_Dilation_dil_eq
import Theorems.hex_03.hex_70.Thm_GlobalTheory_SgInf_Dilation_dd_middle
import Theorems.hex_67.hex_4f.Thm_GlobalTheory_SgInf_Dilation_uw_col
import Theorems.hex_c2.hex_33.Thm_GlobalTheory_SgInf_Dilation_uw_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.Dilation
variable {k r : ℕ}
namespace GlobalTheory.SgInf.Dilation
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (τ : ℝ) {h : Mat k r} (hh : h ∈ UWset k r z) :
    dil k r τ * h = h * dil k r τ := by
  ext i j
  rw [dil_eq, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hj : j.val < r ∨ r + k < j.val
  · rw [uw_col hh hj i]
    split_ifs with e
    · subst e
      rw [one_mul, mul_one]
    · rw [mul_zero, zero_mul]
  · have hj' : r ≤ j.val ∧ j.val ≤ r + k := by omega
    by_cases hi : i.val < r ∨ r + k < i.val
    · rw [uw_zero hh hi hj'.1 hj'.2, mul_zero, zero_mul]
    · rw [dd_middle τ (by omega) (by omega), dd_middle τ hj'.1 hj'.2, one_mul, mul_one]
end GlobalTheory.SgInf.Dilation
