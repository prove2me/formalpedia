-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcCalc.Ibp.chi_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:01:44.885075+00:00
-- url     : https://prove2.me/submissions/4117a49d-892a-416c-a404-0adb664537f3

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_26.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfContinuousOn
import Definitions.hex_95.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevIntegrationByParts
import Theorems.hex_67.hex_3a.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_psi_contDiff
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
namespace GlobalTheory.CompanionTheory.FcCalc.Ibp
theorem _root_.solution (hL : LgFacts) (R : ℝ) : ContDiffOn ℝ ∞ (chi R : Mat n → ℝ) (GLs n) :=
  psi_contDiff.comp_contDiffOn (contDiffOn_const.mul (hL n).2.2.2.1)
end GlobalTheory.CompanionTheory.FcCalc.Ibp
