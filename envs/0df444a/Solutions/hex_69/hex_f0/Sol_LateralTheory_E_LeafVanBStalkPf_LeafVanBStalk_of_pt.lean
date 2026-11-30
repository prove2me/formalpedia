-- Prove2me | solution 1 for LateralTheory.E.LeafVanBStalkPf.LeafVanBStalk_of_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:10:59.686025+00:00
-- url     : https://prove2.me/submissions/ff15e25f-3589-45a4-942d-9c5e688559e3

import Definitions.hex_29.hex_17.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBPf
import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
import Theorems.hex_13.hex_9e.Thm_LateralTheory_E_LeafVanBStalkPf_cov_of_pts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafVanBStalkPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafVanBPf
attribute [instance] SHSys.cat SHSys.filt
namespace LateralTheory.E.LeafVanBStalkPf
theorem _root_.solution (hP : LeafStalkPt) : LeafVanBStalk := by
  intro hy q _ k _ hq i B W s ι _ U m c hc
  exact cov_of_pts q i ι U m c (hP hy q k hq i s ι U m c hc)
end LateralTheory.E.LeafVanBStalkPf
