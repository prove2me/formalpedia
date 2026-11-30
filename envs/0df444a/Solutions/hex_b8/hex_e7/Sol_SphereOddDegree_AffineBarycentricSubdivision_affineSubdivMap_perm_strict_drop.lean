-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_strict_drop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:29:30.485288+00:00
-- url     : https://prove2.me/submissions/60db1a1f-f355-466f-aae3-e95ed8f77d60

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Theorems.hex_42.hex_da.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_perm_drop

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (r : Fin n) (hr : 0 < x r.castSucc) :
    affineSubdivMap n pi x (pi r.succ) <
      affineSubdivMap n pi x (pi r.castSucc) := by
  have hdrop := affineSubdivMap_perm_drop n pi x r
  have hinv : 0 < (r.1 + 1 : Real)⁻¹ := by positivity
  nlinarith [mul_pos hr hinv]
end SphereOddDegree.AffineBarycentricSubdivision
