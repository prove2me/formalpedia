-- Prove2me | solution 1 for NRR.FiniteGenericPerturbation.eval_determinantPath
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:08.676051+00:00
-- url     : https://prove2.me/submissions/05dd9670-caad-40f9-aab0-e697a1288481

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Theorems.hex_3e.hex_a8.Thm_NRR_FiniteGenericPerturbation_eval_matrixPath

set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]
namespace NRR.FiniteGenericPerturbation
theorem _root_.solution (A B : Matrix n n Real) (t : Real) :
    eval t (determinantPath A B) = Matrix.det ((1 - t) • A + t • B) := by
  classical
  unfold determinantPath
  change evalRingHom t (Matrix.det (matrixPath A B)) = _
  rw [RingHom.map_det]
  rw [eval_matrixPath]
end NRR.FiniteGenericPerturbation
