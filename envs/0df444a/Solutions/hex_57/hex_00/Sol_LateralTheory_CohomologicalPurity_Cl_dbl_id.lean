-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.dbl_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:49.820234+00:00
-- url     : https://prove2.me/submissions/7502f99e-894a-4729-a3bc-e322718a8d2c

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Theorems.hex_cb.hex_1a.Thm_LateralTheory_CohomologicalPurity_Cl_inl_map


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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution (P : Arrow Spc) : dbl.map (𝟙 P) = 𝟙 _ := by
  apply pushout.hom_ext
  · change dbl.inl _ ≫ _ = _
    rw [inl_map]; erw [Category.id_comp]
  · change dbl.inr _ ≫ _ = _
    rw [dbl.inr_map]; erw [Category.id_comp]
end LateralTheory.CohomologicalPurity.Cl
