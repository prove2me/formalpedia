-- Prove2me | solution 1 for GroundTheory.Global.QuasiCharacter.norm_ofUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:59.332052+00:00
-- url     : https://prove2.me/submissions/224a48f8-c808-47ac-9f24-415fcb24037a

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology NumberField
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open GroundTheory.Global.QuasiCharacter
variable {K}
namespace GroundTheory.Global.QuasiCharacter
theorem _root_.solution (χ : HeckeCharacter K) (c : IdeleClassGroup K) :
    ‖((ofUnitary χ c : ℂˣ) : ℂ)‖ = 1 := by
  rw [ofUnitary_apply, Circle.norm_coe]
end GroundTheory.Global.QuasiCharacter
