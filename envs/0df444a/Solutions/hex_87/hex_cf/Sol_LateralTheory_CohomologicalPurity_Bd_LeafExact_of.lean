-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.LeafExact_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:59:22.814401+00:00
-- url     : https://prove2.me/submissions/853b32a1-d337-4b45-9275-0205c5749935

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
import Theorems.hex_56.hex_3e.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_exact1
import Theorems.hex_33.hex_01.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_exact2
import Theorems.hex_3c.hex_b5.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_exact3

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
open LateralTheory.CohomologicalPurity.Bd
namespace LateralTheory.CohomologicalPurity.Bd
theorem _root_.solution : LeafExact := by
  intro R _ A B D i l r I h n d hd
  exact ⟨ExactPf.exact1 h n, ExactPf.exact2 h n d hd, ExactPf.exact3 h n d hd⟩
end LateralTheory.CohomologicalPurity.Bd
