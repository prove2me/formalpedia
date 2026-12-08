-- Prove2me | solution 2 for SphereOddDegree.singularCochainComplexFunctor_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:27:50.773367+00:00
-- url     : https://prove2.me/submissions/9df87557-8f25-49ca-992c-8a63a6cb945f

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) {X Y Z : TopCat.{0}ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (singularCochainComplexFunctor R M).map (f ≫ g)
      = (singularCochainComplexFunctor R M).map f
          ≫ (singularCochainComplexFunctor R M).map g := by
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
  | (try unfold singularCochainComplexFunctor; try unfold map; first | rfl | ring | abel | norm_num | simp_all | grind)
