-- Prove2me | solution 1 for SphereOddDegree.mvHomology_exact_X
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:02:37.877155+00:00
-- url     : https://prove2.me/submissions/e4122c2b-bdee-4745-8835-98474c8a9cd1

import Definitions.hex_20.hex_dc.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietorisSES
import Mathlib
import Definitions.hex_5b.hex_c2.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris

set_option autoImplicit true
open CategoryTheory Limits TopologicalSpace ShortComplex
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open Classical
variable (R : Type) [CommRing R] {X : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (mvShortComplex R U V hUV).g i)
      ((mvShortExact R U V hUV).δ i j hij)
      ((mvShortExact R U V hUV).comp_δ i j hij)).Exact :=
  (mvShortExact R U V hUV).homology_exact₃ i j hij
end SphereOddDegree
