-- Prove2me | solution 1 for NUS.uvec_cast_dot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:14:49.366989+00:00
-- url     : https://prove2.me/submissions/34e4a4ce-acb3-4bb4-858b-3829ebc5253a

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
namespace NUS
theorem _root_.solution {R : Type*} [CommRing R] (t : Sym2 (Fin n)) (x : Fin n → R) :
    (fun k => ((uvec t k : ℤ) : R)) ⬝ᵥ x = pairSum x t := by
  induction t using Sym2.ind with
  | _ i j =>
    simp only [uvec_mk, pairSum_mk, dotProduct, Pi.add_apply, Pi.single_apply]
    push_cast
    simp [add_mul, ite_mul, Finset.sum_add_distrib]
end NUS
