-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcCalc.Ibp.lg_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:59:24.451131+00:00
-- url     : https://prove2.me/submissions/bd91c138-00b2-4046-b2ab-fb52a3ccb48c

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_26.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfContinuousOn
import Definitions.hex_95.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevIntegrationByParts
import Theorems.hex_b9.hex_1d.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_exists_coeff
import Theorems.hex_2e.hex_f2.Thm_GlobalTheory_CompanionTheory_WeightIbp_isOpen_invertible
import Theorems.hex_75.hex_0e.Thm_GlobalTheory_CompanionTheory_WeightIbp_val_mem_invertible
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_CompanionTheory_WeightIbp_weight_ibp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcCalc GlobalTheory.CompanionTheory.FcCalc.Ibp
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.WeightIbp (isOpen_invertible val_mem_invertible weight_ibp)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.FcCalc.Ibp
theorem _root_.solution (hL : LgFacts) (X : Mat n) : ∃ C : ℝ, ∀ x ∈ GLs n, |fderiv ℝ lg x (x * X)| ≤ C := by
  obtain ⟨c, hc⟩ := exists_coeff X
  obtain ⟨C, hC⟩ := (hL n).2.2.2.2.2.2
  refine ⟨∑ p, |c p| * C, fun x hx => ?_⟩
  have e : fderiv ℝ lg x (x * X) = ∑ p, c p * fderiv ℝ lg x (x * bs p) := by
    rw [hc, Matrix.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, map_smul, smul_eq_mul]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x hx p) (abs_nonneg _)
end GlobalTheory.CompanionTheory.FcCalc.Ibp
