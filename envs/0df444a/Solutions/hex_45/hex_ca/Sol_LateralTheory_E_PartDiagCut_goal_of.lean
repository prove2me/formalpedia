-- Prove2me | solution 1 for LateralTheory.E.PartDiagCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:18:27.649008+00:00
-- url     : https://prove2.me/submissions/3daa7d5d-8581-4b81-9550-7f94ebb8fafb

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.PartDiagCut
variable {B : Type} [CommRing B]
namespace LateralTheory.E.PartDiagCut
theorem _root_.solution (hdir : PartDirected) (hid : DiagId) (hcomp : DiagComp) (hnat : DiagNat) (hprod : StageProd)
    (ha : PartA) (hb : PartB) (hc : PartC) : LateralTheory.E.HensCut.PartDiag := by
  intro q B _ _ I hB hq
  have := (hdir (B ⧸ I)).1
  have := (hdir (B ⧸ I)).2
  refine ⟨Part (B ⧸ I), inferInstance, inferInstance, diag I hid hcomp, diagβ I hid hcomp hnat, ?_, ?_, ?_, ?_⟩
  · intro P; exact hprod q B I hB hq P
  · intro P; exact ha B I P
  · intro P x hx
    refine ⟨P, 𝟙 P, ?_⟩
    rw [(diag I hid hcomp).map_id, CommRingCat.hom_id]
    exact hb B I P x hx
  · intro P p a₀ hp h1 h2
    obtain ⟨Q, h, a, h3, h4⟩ := hc B I hB P p a₀ hp h1 h2
    exact ⟨Q, homOfLE h, a, h3, h4⟩
end LateralTheory.E.PartDiagCut
