-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_ge_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:37:36.451641+00:00
-- url     : https://prove2.me/submissions/28dbb22f-bd4c-42c4-a44c-914fa5de5b8e

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Theorems.hex_83.hex_11.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_perm_antitone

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
    (x : Delta n) (r s : Fin (n + 1)) (hsr : s <= r) :
    affineSubdivMap n pi x (pi r) <=
      affineSubdivMap n pi x (pi s) :=
  affineSubdivMap_perm_antitone n pi x hsr
end SphereOddDegree.AffineBarycentricSubdivision
