-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.etale_double_inr_sigma_inl_eq_retraction_jj_inr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:03:00.567122+00:00
-- url     : https://prove2.me/submissions/6ae05e25-ee28-426f-999e-2270e504f20d

import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf
import Definitions.hex_95.hex_a2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
import Theorems.hex_d1.hex_80.Thm_LateralTheory_CohomologicalPurity_TubeCut_inr_sig
import Theorems.hex_7f.hex_5c.Thm_LateralTheory_CohomologicalPurity_TubeCut_jj_inl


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
variable {P' P : Arrow Spc} (φ : P' ⟶ P)
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution : dbl.inr (QQ φ) ≫ sig φ ≫ dbl.inl (QQ φ) = (rr φ ≫ jj φ) ≫ dbl.inr (QQ φ) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dbl.inl (QQ φ)) (inr_sig φ)).trans
    ((Category.assoc (rr φ) (jj φ) (dbl.inl (QQ φ))).trans ((congrArg (rr φ ≫ ·) (jj_inl φ)).trans
      (Category.assoc (rr φ) (jj φ) (dbl.inr (QQ φ))).symm)))
end LateralTheory.CohomologicalPurity.TubeCut
