-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.not_hasPositiveInteriorZero_of_vertex_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:17.718157+00:00
-- url     : https://prove2.me/submissions/2927e1f4-51f3-4afb-94a5-6d58167b4418

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Theorems.hex_06.hex_59.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_value_neg_of_vertex_neg

set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap
namespace NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap
theorem _root_.solution
    (hp : Nat.Prime p)
    (F : CoordinateAffineVertexMap p)
    (hneg : ∀ c i, F.vertexValue c i < 0)
    (s : Simplex p (p - 1)) :
    ¬ F.HasPositiveInteriorZero hp s := by
  rintro ⟨w, hw, hdev, hmean⟩
  have hi : ∀ i : Fin p, F.value s w i < 0 := F.value_neg_of_vertex_neg s w hneg
  have hmeanneg : F.mean hp s w < 0 := by
    unfold mean coordinateMean
    haveI : Nonempty (Fin p) := ⟨⟨0, hp.pos⟩⟩
    have hsumneg : (∑ i : Fin p, F.value s w i) < 0 :=
      Finset.sum_neg (fun i _ => hi i) Finset.univ_nonempty
    exact div_neg_of_neg_of_pos hsumneg (by exact_mod_cast hp.pos)
  linarith
end NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap
