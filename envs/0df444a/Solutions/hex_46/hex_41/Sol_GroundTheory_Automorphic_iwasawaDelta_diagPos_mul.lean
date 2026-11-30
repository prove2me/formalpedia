-- Prove2me | solution 1 for GroundTheory.Automorphic.iwasawaDelta_diagPos_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:46:56.284131+00:00
-- url     : https://prove2.me/submissions/037a4732-d430-407b-b23d-e3f16783fef6

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_83.hex_f8.Thm_GroundTheory_Automorphic_iwasawaDelta_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [MeasurableSpace (GL n 𝕜)] [BorelSpace (GL n 𝕜)]
namespace GroundTheory.Automorphic
theorem _root_.solution (a b : diagPosSubgroup n 𝕜) :
    iwasawaDelta ((a * b : diagPosSubgroup n 𝕜) : GL n 𝕜) =
      iwasawaDelta (a : GL n 𝕜) * iwasawaDelta (b : GL n 𝕜) :=
  iwasawaDelta_mul (diagPosSubgroup_le_upperPosSubgroup a.2).1
    (diagPosSubgroup_le_upperPosSubgroup b.2).1
end GroundTheory.Automorphic
