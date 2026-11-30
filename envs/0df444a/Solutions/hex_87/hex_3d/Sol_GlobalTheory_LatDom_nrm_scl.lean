-- Prove2me | solution 1 for GlobalTheory.LatDom.nrm_scl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:59:11.773054+00:00
-- url     : https://prove2.me/submissions/15826bd8-fe7d-44b3-b306-5b242eca4272

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.LatDom
theorem _root_.solution (t : ℝ) (ht : 0 < t) (x : MatInf E j) : nrm (scl t x) = t * nrm x := by
  unfold nrm
  change ‖t • (show InfinitePlace E → Fin j → Fin j → ℂ from x)‖ = _
  rw [norm_smul, Real.norm_of_nonneg ht.le]
end GlobalTheory.LatDom
