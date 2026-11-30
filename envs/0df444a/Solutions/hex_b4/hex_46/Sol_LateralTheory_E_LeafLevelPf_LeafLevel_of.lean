-- Prove2me | solution 1 for LateralTheory.E.LeafLevelPf.LeafLevel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:33:11.162818+00:00
-- url     : https://prove2.me/submissions/103e045e-d356-499f-a4dc-753e847e8f20

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafLevelPf
namespace LateralTheory.E.LeafLevelPf
theorem _root_.solution (hRel : LateralTheory.E.t_E6Cut.LeafRel) (hD : LeafDisc) (hF : LeafFilt) :
    LateralTheory.E.t_E6Cut.LeafLevel := by
  intro hA1 R _ F c E E' f h
  unfold LateralTheory.E.t_E6Cut.Conn
  rw [hRel R F c]
  apply hF hA1 R F c f
  intro p n hn
  apply hD R F _ n
  have hp := h p
  unfold LateralTheory.E.t_E6Cut.Conn at hp
  rw [hRel R F (c - p)] at hp
  exact hp n hn
end LateralTheory.E.LeafLevelPf
