-- Prove2me | solution 1 for LateralTheory.E.Bridge_yfiPf.Bridge_of_geo_pack
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:04:50.403256+00:00
-- url     : https://prove2.me/submissions/27983bf4-ad34-4225-87dc-ea27f6a205dd

import Definitions.hex_3a.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_NeighbourhoodKilling
import Definitions.hex_c3.hex_01.Def_Development_EtaleCohomology_EtaleSheaves_BridgeYfiPf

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
open LateralTheory LateralTheory.E LateralTheory.E.Bridge_yfiPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling.Nbhd
  LateralTheory.E.NeighbourhoodKilling LateralTheory.E.SecondDegreeKilling
namespace LateralTheory.E.Bridge_yfiPf
theorem _root_.solution (hG : Geo) (hP : Pack) : Bridge := by
  intro hH q _ k _ hq i B W Y toK ι _ p hp U m z u
  obtain ⟨S⟩ := hG hH q k hq i toK ι p hp U m u
  exact hP q i p ι U m u S z
end LateralTheory.E.Bridge_yfiPf
