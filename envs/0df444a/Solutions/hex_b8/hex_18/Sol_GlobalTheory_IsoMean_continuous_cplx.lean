-- Prove2me | solution 1 for GlobalTheory.IsoMean.continuous_cplx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:20:38.102405+00:00
-- url     : https://prove2.me/submissions/1449fe69-4773-4f1f-b41d-b9c6763e6a25

import Mathlib
import Definitions.hex_a2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefIntegralEq
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoMean
variable {D : D7} (V W : HSp D) {k : ℕ} (B : Fin k → Matrix (Fin W.rank) (Fin V.rank) D.host.E)
namespace GlobalTheory.IsoMean
theorem _root_.solution : Continuous (cplx V W B) := by
  unfold cplx
  refine continuous_finset_sum _ fun i _ => ?_
  exact (continuous_id.matrix_elem 0 i).smul continuous_const
end GlobalTheory.IsoMean
