-- Prove2me | solution 3 for SphereOddDegree.singularCochainComplexFunctor_map_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:11.67319+00:00
-- url     : https://prove2.me/submissions/e7e8ed74-1259-4ab5-a6e4-4bda40264e55

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (X : TopCat.{0}ᵒᵖ) :
    (singularCochainComplexFunctor R M).map (𝟙 X) = 𝟙 _ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold singularCochainComplexFunctor; try unfold map; first | rfl | simp_all | ring | omega | grind | aesop)
