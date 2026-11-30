-- Prove2me | solution 1 for GlobalTheory.NormSum.Pair.eqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:41:24.93015+00:00
-- url     : https://prove2.me/submissions/8de67335-a039-40d2-a317-ed64d7355d3e

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Theorems.hex_02.hex_e7.Thm_GlobalTheory_NormSum_Pair_even_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NormSum
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ}
namespace GlobalTheory.NormSum
namespace Pair
theorem _root_.solution (P : Pair D cc δ t0 Q) (h : Inp D) : oddEq D cc δ P.a P.d P.e0 :=
  h.eqv cc δ t0 P.a P.d P.e0 P.crv P.pt0 P.even_mul P.vac
end Pair
end GlobalTheory.NormSum
