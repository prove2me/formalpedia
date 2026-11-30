-- Prove2me | solution 1 for Formalism.L2.Th1.D.GaussNormEstimates.normZ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:01:52.370244+00:00
-- url     : https://prove2.me/submissions/b5f754a5-fbbf-49ae-a7c8-76de4a0e1a32

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.D.GaussNormEstimates
variable {l : ℕ} [hl : Fact l.Prime]
namespace Formalism.L2.Th1.D.GaussNormEstimates
theorem _root_.solution (a : ℤ) : ‖(a : ℂ_[l])‖ = ‖(a : ℚ_[l])‖ := by
  rw [← norm_algebraMap' ℂ_[l] (a : ℚ_[l]), map_intCast]
end Formalism.L2.Th1.D.GaussNormEstimates
