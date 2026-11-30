-- Prove2me | solution 1 for GroundTheory.Global.QuasiCharacter.norm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:58.612343+00:00
-- url     : https://prove2.me/submissions/4d9c74e1-79d7-439f-82e9-984a3842f264

import Mathlib
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
import Definitions.hex_05.hex_7c.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition
import Theorems.hex_69.hex_2d.Thm_GroundTheory_Global_QuasiCharacter_ofUnitary_unitaryPart_mul_modulePow_exponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.QuasiCharacter
variable {K : Type*} [Field K] [NumberField K]
variable (ψ : QuasiCharacter K)
namespace GroundTheory.Global.QuasiCharacter
theorem _root_.solution (c : IdeleClassGroup K) :
    ‖((ψ c : ℂˣ) : ℂ)‖ = (IdeleClassGroup.ideleModule K c : ℝ) ^ ψ.exponent := by
  conv_lhs => rw [← ψ.ofUnitary_unitaryPart_mul_modulePow_exponent]
  exact norm_ofUnitary_mul_modulePow _ _ _
end GroundTheory.Global.QuasiCharacter
