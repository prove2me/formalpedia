-- Prove2me | solution 1 for GroundTheory.Global.differentiable_tateZeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:22:44.981773+00:00
-- url     : https://prove2.me/submissions/bc5fc7cd-a82a-4207-b137-cc756916d202

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Theorems.hex_5c.hex_ad.Thm_GroundTheory_Global_differentiable_tateZetaAt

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
theorem _root_.solution {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K) {χ : HeckeCharacter K}
    (hχ : ∃ v : normOneSubgroup K, χ.toIdele (v : IdeleGroup K) ≠ 1) :
    Differentiable ℂ (tateZeta F χ) :=
  differentiable_tateZetaAt (Classical.arbitrary _) hF hχ
end GroundTheory.Global
