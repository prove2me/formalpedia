-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.childPositiveIndex_right_eq_deviationIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:06.562685+00:00
-- url     : https://prove2.me/submissions/9dbed394-d5e4-48ef-931e-353938334465

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Theorems.hex_19.hex_14.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_positiveLocalZeroIndex_eq_localZeroIndex_of_vertex_pos
import Theorems.hex_f5.hex_f4.Thm_NRR_FoxNeuwirthOrderComplex_childCoordinateVertexMap_right_pos
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
namespace NRR.FoxNeuwirthOrderComplex
theorem _root_.solution
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (C : BodySpace K A) :
    AffinePrismObstruction.positiveIndex hp
      (childCoordinateVertexMap hp hA phi (C, SignedInterval.right)) =
      fun q =>
        ((childCoordinateVertexMap hp hA phi
          (C, SignedInterval.right)).deviation hp).localZeroIndex
            (ReferenceAffineOrbitCount.topRepr hp q) := by
  funext q
  exact CoordinateAffineVertexMap.positiveLocalZeroIndex_eq_localZeroIndex_of_vertex_pos
    hp _ (childCoordinateVertexMap_right_pos hp hA phi C) _
end NRR.FoxNeuwirthOrderComplex
