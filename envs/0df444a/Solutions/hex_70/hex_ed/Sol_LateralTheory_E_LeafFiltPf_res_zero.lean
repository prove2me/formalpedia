-- Prove2me | solution 1 for LateralTheory.E.LeafFiltPf.res_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:50:31.634056+00:00
-- url     : https://prove2.me/submissions/f8fbd7a9-d645-4989-b454-20381781bf48

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_2f.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_LeafFiltPf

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafFiltPf
variable {R : Type} [CommRing R] (K : Cx R) (F : Shv R) (n : ℤ)
namespace LateralTheory.E.LeafFiltPf
theorem _root_.solution (q : ℤ) (hq : q < 0) : IsZero ((res R F).X q) := by
  have : (res R F).IsStrictlyGE 0 := by unfold res; infer_instance
  exact CochainComplex.isZero_of_isStrictlyGE _ 0 q (by omega)
end LateralTheory.E.LeafFiltPf
