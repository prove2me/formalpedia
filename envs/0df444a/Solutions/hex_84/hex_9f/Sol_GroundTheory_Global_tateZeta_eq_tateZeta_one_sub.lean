-- Prove2me | solution 1 for GroundTheory.Global.tateZeta_eq_tateZeta_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:20:33.97856+00:00
-- url     : https://prove2.me/submissions/8ccc0893-3e95-438a-842c-d65cec894cb9

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Theorems.hex_97.hex_17.Thm_GroundTheory_Global_tateZetaAt_one_sub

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
theorem _root_.solution {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K)
    (χ : HeckeCharacter K) (s : ℂ) :
    tateZeta F χ s = tateZeta (adelicFourier K F) χ⁻¹ (1 - s) := by
  have h := tateZetaAt_one_sub (Classical.arbitrary (InfinitePlace K)) hF χ (1 - s)
  rw [sub_sub_cancel] at h
  exact h
end GroundTheory.Global
