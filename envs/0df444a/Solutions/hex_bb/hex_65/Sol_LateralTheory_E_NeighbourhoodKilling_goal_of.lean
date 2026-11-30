-- Prove2me | solution 1 for LateralTheory.E.NeighbourhoodKilling.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:40:02.430823+00:00
-- url     : https://prove2.me/submissions/bd884a81-20ea-4fd3-8f61-46ce7043bfd3

import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Definitions.hex_ae.hex_41.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPf
import Definitions.hex_3a.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_NeighbourhoodKilling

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
open LateralTheory LateralTheory.E LateralTheory.E.NeighbourhoodKilling
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling.Nbhd
namespace LateralTheory.E.NeighbourhoodKilling
theorem _root_.solution (hF : PairFive) (_hO : ObsExact) (_hN : ObsNat) (hB : Bridge) : LeafKillNbhd := by
  intro hH q _ k _ hq i B W Y toK ι _ p hp U m z hz u
  obtain ⟨J, _, _, T, j0, x0, A, _, t, hSH, hlim, hst⟩ := hB hH q k hq i toK ι p hp U m z u
  obtain ⟨j, f, hf⟩ := hF J T j0 x0 (hlim (hz A t hSH))
  exact hst j f hf
end LateralTheory.E.NeighbourhoodKilling
