-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.eq_zero_of_mulVec_eq_zero_of_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:03:40.107006+00:00
-- url     : https://prove2.me/submissions/2a388e34-3122-48cb-962e-9e3e7b2d78db

import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Order.Support
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators Matrix
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
open MaximalFlagCode TopFlagSubdivision PrimeOrbitCycle
namespace NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n Real) (hdet : Matrix.det A ≠ 0)
    {v : n → Real} (hmul : A *ᵥ v = 0) : v = 0 := by
  by_contra hv
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hmul⟩)
end NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
