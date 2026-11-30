-- Prove2me | solution 1 for LateralTheory.E.SecondDegreeKilling.Nbhd.LeafKill2_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:51:18.41383+00:00
-- url     : https://prove2.me/submissions/5e53b5dc-1eeb-44fc-8f91-4033e5a14375

import Definitions.hex_2f.hex_64.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling
import Definitions.hex_c0.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_HkpullComp
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Theorems.hex_f9.hex_ed.Thm_LateralTheory_E_SecondDegreeKilling_Nbhd_killPt_of
import Theorems.hex_a1.hex_a6.Thm_LateralTheory_E_SecondDegreeKilling_LeafKill2_of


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
open LateralTheory LateralTheory.E LateralTheory.E.SecondDegreeKilling LateralTheory.E.SecondDegreeKilling.Nbhd
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling.Comp
namespace LateralTheory.E.SecondDegreeKilling.Nbhd
theorem _root_.solution (hN : LeafKillNbhd) (hW : LateralTheory.E.SecondDegreeKilling.LeafPtW) (hV : LateralTheory.E.SecondDegreeKilling.LeafPtV) :
    LeafKill2 :=
  LateralTheory.E.SecondDegreeKilling.LeafKill2_of (killPt_of hN) hW hV
end LateralTheory.E.SecondDegreeKilling.Nbhd
