-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.determinant_ofCoordinateAffineVertexMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:21:54.047517+00:00
-- url     : https://prove2.me/submissions/a0c4ac26-9463-402c-bd74-a61e39097cc3

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_3a.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceSubdivisionRegular
import Theorems.hex_c5.hex_69.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_augmentedMatrix_ofCoordinateAffineVertexMap_eq_mul

set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
theorem _root_.solution
    (hp : Nat.Prime p) (N : Nat)
    (F : CoordinateAffineVertexMap p) (q : TopCell hp N) :
    determinant hp N (ofCoordinateAffineVertexMap F) q =
      (F.deviation hp).determinant (ReferenceAffineOrbitCount.topRepr hp q.1) *
        Matrix.det (AffineSubdivisionDeterminant.iterVertexMatrix (p - 1) N
          (fun k => Simplex.refinementIndexPerm (q.2 k))) := by
  unfold determinant
  rw [augmentedMatrix_ofCoordinateAffineVertexMap_eq_mul, Matrix.det_mul]
  rfl
end NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
