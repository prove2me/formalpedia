-- Prove2me | solution 1 for NRR.AAK.referenceCoordinate_vertex_lt_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:19:59.51249+00:00
-- url     : https://prove2.me/submissions/6c62c21f-8bb6-468f-a7db-c3d7423fa792

import Definitions.hex_08.hex_19.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceCoordinateLift
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_6e.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_PositiveReferenceCoordinateMap

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.AAK
open scoped BigOperators
open FoxNeuwirthOrderComplex
variable {p : Nat}
namespace NRR.AAK
theorem _root_.solution
    (hp : Nat.Prime p) (c : BarredPermutation p) (i : Fin p) :
    |(referenceCoordinateMap hp).vertexValue c i| < referenceCoordinateAbsBound hp := by
  unfold referenceCoordinateAbsBound
  have hinner : |(referenceCoordinateMap hp).vertexValue c i| ≤
      ∑ i' : Fin p, |(referenceCoordinateMap hp).vertexValue c i'| := by
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun i' : Fin p => |(referenceCoordinateMap hp).vertexValue c i'|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have houter : (∑ i' : Fin p, |(referenceCoordinateMap hp).vertexValue c i'|) ≤
      ∑ c' : BarredPermutation p, ∑ i' : Fin p,
        |(referenceCoordinateMap hp).vertexValue c' i'| := by
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun c' : BarredPermutation p =>
        ∑ i' : Fin p, |(referenceCoordinateMap hp).vertexValue c' i'|)
      (fun c' _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ c)
  have hle := hinner.trans houter
  linarith
end NRR.AAK
