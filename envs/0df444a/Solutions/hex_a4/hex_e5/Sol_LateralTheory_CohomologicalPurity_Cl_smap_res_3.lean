-- Prove2me | solution 3 for LateralTheory.CohomologicalPurity.Cl.smap_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:24:14.346621+00:00
-- url     : https://prove2.me/submissions/e186f6d2-f3e3-4ec6-bd8c-db128e4d1052

import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Definitions.hex_4f.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescOSepPf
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
theorem solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (f : V ⟶ U) (x : Sec F U) :
    Sec.map φ (Sec.res f x) = Sec.res f (Sec.map φ x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Sec.map; try unfold Sec.res; first | rfl | ring | abel | norm_num | simp_all | grind)
