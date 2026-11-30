-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.Oriented.baseFacetVertex_side
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:59.896044+00:00
-- url     : https://prove2.me/submissions/dfe618b9-9535-4f9c-9ce7-dc10d7144c01

import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.Oriented
open SphereOddDegree.AffineBarycentricSubdivision
namespace NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.Oriented
theorem _root_.solution
    (d : Nat) (k : Fin (d + 2)) (q : Cell d) (i : Fin (d + 2)) :
    baseFacetVertex (d + 1) (sideCell d k q) i =
      sidePoint d k (vertex d q i) :=
  vertex_succ_side d k q i
end NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.Oriented
