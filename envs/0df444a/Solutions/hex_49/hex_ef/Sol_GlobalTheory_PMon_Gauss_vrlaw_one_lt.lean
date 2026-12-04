-- Prove2me | solution 1 for GlobalTheory.PMon.Gauss.vrlaw_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:39:49.421672+00:00
-- url     : https://prove2.me/submissions/0212ab17-85f2-4814-8aa8-cd118c8f0ca1

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_6e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaussGCTarget
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupMonomialHolderLogConvexStatement
import Definitions.hex_a0.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocyclePartialSumIterateSuccStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisRadiusPosDefiniteStatement
import Definitions.hex_05.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisValuationRadiusLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.PMon.Gauss
theorem _root_.solution : (1 : ℝ) < l := by
  exact_mod_cast (Fact.out : l.Prime).one_lt
end GlobalTheory.PMon.Gauss
