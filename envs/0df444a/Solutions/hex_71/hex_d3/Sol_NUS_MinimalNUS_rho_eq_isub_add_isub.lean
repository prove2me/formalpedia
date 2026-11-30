-- Prove2me | solution 1 for NUS.MinimalNUS.rho_eq_isub_add_isub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:05:53.060683+00:00
-- url     : https://prove2.me/submissions/61b6cc70-9145-4e3b-9a5c-9c71b86cf2d7

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Theorems.hex_36.hex_92.Thm_NUS_isub_apply

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}
namespace NUS.MinimalNUS
theorem _root_.solution (S : MinimalNUS p n) (P : S.Pairing) {i j i' j' : Fin n}
    (hEq : P.μ s(i, j) = s(i', j')) :
    S.rho P s(i, j) = fun k => isub i i' k + isub j j' k := by
  funext k
  simp only [rho, hEq, uvec_mk, Pi.sub_apply, Pi.add_apply, isub_apply, Pi.single_apply]
  ring
end NUS.MinimalNUS
