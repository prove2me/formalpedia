-- Prove2me | solution 1 for SphereOddDegree.mvShortComplex_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:52:12.055115+00:00
-- url     : https://prove2.me/submissions/022a5ccc-f15e-40a6-ae2e-24ff1a6fe3e3

import Mathlib
import Definitions.hex_57.hex_1b.Def_NRR_OddSphereDegree_AlgebraicTopology_CoordinateProjection
import Definitions.hex_ea.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsQuasiIso
import Definitions.hex_20.hex_dc.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietorisSES
import Theorems.hex_02.hex_3c.Thm_SphereOddDegree_mvShortComplex_degreewise_shortExact

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits TopologicalSpace
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open Classical
variable (R : Type) [CommRing R] {X : TopCat.{0}}
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SphereOddDegree
theorem _root_.solution (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    (mvShortComplex R U V hUV).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact (mvShortComplex R U V hUV)
    (mvShortComplex_degreewise_shortExact R U V hUV)
end SphereOddDegree
