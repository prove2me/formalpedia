-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafLocCutAug.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:47:35.595728+00:00
-- url     : https://prove2.me/submissions/e5b24ed4-d85d-4d25-874d-8f217e9463ae

import Definitions.hex_7b.hex_d3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCut
import Definitions.hex_0e.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCutAug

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
namespace LeafLocCutAug
theorem _root_.solution (hq : LeafQisLocal) (hl : LeafAugLocal) : EtaleLocAug := by
  intro J _ D X c ho hcov hdir hc R _
  exact hq R _ _ (aug _ hc) (fun n => (hl J D X c ho hcov hdir hc R n).1) (fun n => (hl J D X c ho hcov hdir hc R n).2)
end LeafLocCutAug
end LateralTheory.CohomologicalPurity.TubeCut
