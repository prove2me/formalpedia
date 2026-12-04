-- Prove2me | solution 1 for GroundTheory.Global.thetaConstant_eq_volume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:59:34.377349+00:00
-- url     : https://prove2.me/submissions/86d1dfc5-7aa5-46ab-9c32-47169a72cca9

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Theorems.hex_fa.hex_e3.Thm_GroundTheory_Global_setIntegral_char_eq_volume


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory Complex
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution {χ : HeckeCharacter K}
    (hχ : ∀ v : normOneSubgroup K, χ.toIdele (v : IdeleGroup K) = 1) (F : 𝔸[K] → ℂ) :
    thetaConstant F χ = ((normOneClassMeasure K Set.univ).toReal : ℂ) * F 0 := by
  rw [thetaConstant, setIntegral_char_eq_volume hχ, mul_comm]
end GroundTheory.Global
