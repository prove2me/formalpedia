-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.LeafCmpId_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:47:23.872141+00:00
-- url     : https://prove2.me/submissions/0b32371b-7160-4f0c-af0b-0212de263b30

import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCmpPf
import Definitions.hex_70.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCmpPfId
import Theorems.hex_cf.hex_79.Thm_LateralTheory_CohomologicalPurity_Cl_le_map_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution : LeafCmpId := fun _ _ F F₀ C _ φ ψ e =>
  le_antisymm (le_map_of F F₀ C φ ψ e) (le_map_of F₀ F C ψ φ e.symm)
end LateralTheory.CohomologicalPurity.Cl
