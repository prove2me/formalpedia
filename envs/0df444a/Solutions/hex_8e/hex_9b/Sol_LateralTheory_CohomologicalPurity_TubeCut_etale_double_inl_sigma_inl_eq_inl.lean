-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.etale_double_inl_sigma_inl_eq_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:02:59.624255+00:00
-- url     : https://prove2.me/submissions/1fdc3a04-2af2-49c2-91bd-5bdf84dd60f4

import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf
import Definitions.hex_95.hex_a2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
import Theorems.hex_95.hex_7f.Thm_LateralTheory_CohomologicalPurity_TubeCut_inl_sig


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
theorem _root_.solution : dbl.inl (QQ φ) ≫ sig φ ≫ dbl.inl (QQ φ) = dbl.inl (QQ φ) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dbl.inl (QQ φ)) (inl_sig φ)).trans (Category.id_comp _))
end LateralTheory.CohomologicalPurity.TubeCut
