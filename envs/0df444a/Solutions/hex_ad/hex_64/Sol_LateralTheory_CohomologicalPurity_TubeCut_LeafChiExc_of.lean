-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafChiExc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:39:52.445915+00:00
-- url     : https://prove2.me/submissions/231a2845-862b-489f-ae10-7e7d93185816

import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf
import Definitions.hex_95.hex_a2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
import Theorems.hex_ee.hex_e4.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafCokPush_of
import Theorems.hex_3d.hex_ea.Thm_LateralTheory_CohomologicalPurity_EtaleExcIdent
import Theorems.hex_5b.hex_f9.Thm_LateralTheory_CohomologicalPurity_LeafExcCx_of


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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (hS : LeafChiSq) : LeafChiExc := by
  intro q P' P φ
  exact LateralTheory.CohomologicalPurity.LeafExcCx_of LateralTheory.CohomologicalPurity.EtaleExcIdent q (chi φ)
    (LeafCokPush_of q _ _ _ _ ((chains (ZMod q)).map_isPushout (hS φ)))
end LateralTheory.CohomologicalPurity.TubeCut
