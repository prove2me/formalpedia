-- Prove2me | solution 1 for GroundTheory.Global.tateZetaAt_eq_globalZeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:24:49.752158+00:00
-- url     : https://prove2.me/submissions/b4200c00-efba-49f6-9585-ad9fae3b7159

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Theorems.hex_53.hex_b1.Thm_P2M_GroundTheory_Global_globalZeta_eq___512743750fc4
import Theorems.hex_ce.hex_79.Thm_GroundTheory_Global_tateZetaAt_eq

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
theorem _root_.solution (w : InfinitePlace K) {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K)
    (χ : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) : tateZetaAt w F χ s = globalZeta F χ s := by
  rw [tateZetaAt_eq w hF, globalZeta_eq_Λ w hF χ hs]
end GroundTheory.Global
