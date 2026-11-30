-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.negativeReference_localIndex_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:27:15.97256+00:00
-- url     : https://prove2.me/submissions/27af3507-7a44-44c4-a7f3-606b848e2a99

import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
import Definitions.hex_11.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedReferenceApproximation
import Theorems.hex_21.hex_a1.Thm_NRR_AAK_negativeEquivariantReferenceCoordinateMap_global_neg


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
    (hp : Nat.Prime p) (q : TopCell hp 0) :
    localIndex hp 0
        (ofCoordinateAffineVertexMap (AAK.negativeEquivariantReferenceCoordinateMap hp)) q = 0 := by
  classical
  unfold localIndex
  rw [if_neg]
  rintro ⟨w, hw, hdev, hmean⟩
  let x := chart hp 0 q (StandardSimplex.toDelta w)
  have hneg := AAK.negativeEquivariantReferenceCoordinateMap_global_neg hp x
  have hmeanneg : coordinateMean hp.pos
      (value hp 0
        (ofCoordinateAffineVertexMap (AAK.negativeEquivariantReferenceCoordinateMap hp)) q w) < 0 := by
    rw [value_zero_ofCoordinateAffineVertexMap]
    unfold coordinateMean
    haveI : Nonempty (Fin p) := ⟨⟨0, hp.pos⟩⟩
    exact div_neg_of_neg_of_pos
      (Finset.sum_neg (fun i _ => hneg i) Finset.univ_nonempty)
      (by exact_mod_cast hp.pos)
  linarith
end NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
