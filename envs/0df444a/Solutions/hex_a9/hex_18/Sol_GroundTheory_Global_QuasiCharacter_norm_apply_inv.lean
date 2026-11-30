-- Prove2me | solution 1 for GroundTheory.Global.QuasiCharacter.norm_apply_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:44:51.542862+00:00
-- url     : https://prove2.me/submissions/1301372a-9bcf-4a19-932d-8ecfaea25973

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
variable (ψ : QuasiCharacter K)
namespace GroundTheory.Global.QuasiCharacter
theorem _root_.solution (c : IdeleClassGroup K) :
    ‖((ψ c⁻¹ : ℂˣ) : ℂ)‖ = ‖((ψ c : ℂˣ) : ℂ)‖⁻¹ := by
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv]
end GroundTheory.Global.QuasiCharacter
