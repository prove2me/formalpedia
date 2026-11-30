-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafHensH_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:30.289102+00:00
-- url     : https://prove2.me/submissions/f7549d11-4fc0-4767-bbfb-74257300707f

import Definitions.hex_1d.hex_34.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPf
import Definitions.hex_68.hex_0f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensHPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution : LeafHensH := by
  intro hH q _ C _ K hK hq i
  exact hH.2.2.2.2.2.2.2.2.2.2.2 q C K hq i
end LateralTheory.CohomologicalPurity.TubeCut
