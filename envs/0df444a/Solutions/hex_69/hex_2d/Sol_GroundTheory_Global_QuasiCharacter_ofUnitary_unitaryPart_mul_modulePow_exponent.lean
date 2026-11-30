-- Prove2me | solution 1 for GroundTheory.Global.QuasiCharacter.ofUnitary_unitaryPart_mul_modulePow_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:35:01.711817+00:00
-- url     : https://prove2.me/submissions/3e53796b-b3d5-45d3-942c-bf81c7e34529

import Mathlib
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
import Definitions.hex_05.hex_7c.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition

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
theorem _root_.solution :
    ofUnitary ψ.unitaryPart * modulePow (ψ.exponent : ℂ) = ψ :=
  MulEquiv.ofBijective_apply_symm_apply (n := ψ) ofUnitaryMulModulePow ofUnitaryMulModulePow_bijective
end GroundTheory.Global.QuasiCharacter
