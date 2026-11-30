-- Prove2me | solution 1 for LateralTheory.E.LeafKill1V2Cut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:51:17.68041+00:00
-- url     : https://prove2.me/submissions/34c7c3d5-c142-45bd-ac04-995c3e0e4851

import Definitions.hex_17.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafKill1Of
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Definitions.hex_60.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_RTEqZeroOfPtA
import Theorems.hex_97.hex_5d.Thm_LateralTheory_E_LeafKill1V2Cut_rT_eq_zero_of_ptA
import Theorems.hex_f9.hex_ed.Thm_LateralTheory_E_SecondDegreeKilling_Nbhd_killPt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafKill1V2Cut
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut
namespace LateralTheory.E.LeafKill1V2Cut
theorem _root_.solution (hN : LateralTheory.E.SecondDegreeKilling.Nbhd.LeafKillNbhd) (hW : LateralTheory.E.SecondDegreeKilling.LeafPtW)
    (hV : LateralTheory.E.LeafKill1Pf.LeafPtV) : LateralTheory.E.LeafDegCut.LeafKill1 := by
  intro hH q _ k _ hq i B W Y0 Y1 Y2 s ι _ V hV' p g1 g2 hp hp1 hp2 hSHV U y
  refine LateralTheory.E.SecondDegreeKilling.Nbhd.killPt_of hN hH q k hq i s ι (g2 ≫ g1 ≫ p) hp2 U 1 (gY q i (g1 ≫ p) g2 ι U 1 y) ?_
  intro A _ t hA
  by_cases h : Set.range (t ≫ U.hom : Sp A ⟶ B) ⊆ (V : Set B)
  · exact rT_eq_zero_of_ptA q i (g2 ≫ g1 ≫ p) ι U t 1 _ (hV hH q k hq i s ι V hV' p g1 g2 hp hp1 hp2 hSHV U y A t hA h)
  · have := hW hH q k hq i s ι V hV' (g2 ≫ g1 ≫ p) hp2 A (t ≫ U.hom) hA h 1
    exact Subsingleton.elim _ _
end LateralTheory.E.LeafKill1V2Cut
