-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.LeafGeo_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:01:49.49605+00:00
-- url     : https://prove2.me/submissions/4b5e4af6-5e8e-4428-ab21-de010023b866

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_67.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGeoPf
import Theorems.hex_a6.hex_46.Thm_LateralTheory_CohomologicalPurity_Thom_GeoPf_part3
import Theorems.hex_63.hex_1a.Thm_LateralTheory_CohomologicalPurity_Thom_GeoPf_part2
import Theorems.hex_c7.hex_fa.Thm_LateralTheory_CohomologicalPurity_Thom_GeoPf_part1
import Theorems.hex_43.hex_fa.Thm_LateralTheory_CohomologicalPurity_Thom_GeoPf_part4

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
namespace LateralTheory.CohomologicalPurity.Thom
theorem _root_.solution : LeafGeo :=
  ⟨GeoPf.part1, GeoPf.part2, GeoPf.part3, GeoPf.part4⟩
end LateralTheory.CohomologicalPurity.Thom
