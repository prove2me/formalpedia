-- Prove2me | solution 1 for NUS.MinimalNUS.mem_ker_Bt_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:59:56.529429+00:00
-- url     : https://prove2.me/submissions/a31d477b-4cc5-4329-a83e-f822816666bd

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
variable [Fact p.Prime]
namespace NUS.MinimalNUS
theorem _root_.solution {y : Fin n → ZMod p}
    (h1 : y ⬝ᵥ (fun _ => (1 : ZMod p)) = 0) (ha : y ⬝ᵥ (fun i => S.a i) = 0) :
    y ∈ LinearMap.ker (Bt S).mulVecLin := by
  rw [LinearMap.mem_ker]
  funext r
  fin_cases r
  · simpa [Bt, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct_comm] using h1
  · simpa [Bt, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct_comm] using ha
end NUS.MinimalNUS
