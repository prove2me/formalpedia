-- Prove2me | solution 1 for GroundTheory.Global.SemiLocal.valued_algebraMap_int_lt_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T00:08:01.463481+00:00
-- url     : https://prove2.me/submissions/77549446-0f44-487e-bfb2-ef843a209efd

import Mathlib
import Definitions.hex_3d.hex_9b.Def_GroundTheory_GlobalFields_SemilocalAlgebras_ContinuousCompletionMap
import Definitions.hex_eb.hex_85.Def_GroundTheory_GlobalFields_SemilocalAlgebras_LocalDegree
import Theorems.hex_bf.hex_c6.Thm_GroundTheory_Global_SemiLocal_valued_algebraMap_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField WithZero
noncomputable section
open GroundTheory.Global.SemiLocal
variable {F : Type*} [Field F] [NumberField F] (u : HeightOneSpectrum (𝓞 F))
namespace GroundTheory.Global.SemiLocal
theorem _root_.solution (b : 𝓞 F) :
    Valued.v (algebraMap (𝓞 F) (u.adicCompletion F) b) < 1 ↔ b ∈ u.asIdeal := by
  rw [valued_algebraMap_int]
  exact u.intValuation_lt_one_iff_mem b
end GroundTheory.Global.SemiLocal
