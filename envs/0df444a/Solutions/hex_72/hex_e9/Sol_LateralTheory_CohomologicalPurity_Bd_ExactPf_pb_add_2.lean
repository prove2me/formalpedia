-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Bd.ExactPf.pb_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:26:55.284042+00:00
-- url     : https://prove2.me/submissions/439fe13c-d3ed-4795-93fa-b5d66e1b0c88

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.ExactPf
variable {R : Type} [CommRing R] {A B D I : Cx R}
theorem solution (f : A ⟶ B) {n : ℤ} (c c' : Cochain B I n) : pb f (c + c') = pb f c + pb f c' := by 
  first | rfl | exact map_add _ _ _ | (ext; rfl) | (ext _ _; rfl)
