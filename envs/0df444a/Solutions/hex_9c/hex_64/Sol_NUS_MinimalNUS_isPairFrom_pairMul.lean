-- Prove2me | solution 1 for NUS.MinimalNUS.isPairFrom_pairMul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:09:40.966663+00:00
-- url     : https://prove2.me/submissions/e8ce816f-0747-470a-a6c1-76b143aa4296

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Theorems.hex_fe.hex_6b.Thm_NUS_MinimalNUS_mem_carrier

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
namespace NUS.MinimalNUS
theorem _root_.solution (t : Sym2 (Fin n)) : IsPairFrom S.carrier (S.pairMul t) := by
  induction t using Sym2.ind with
  | _ i j =>
    refine ⟨by simp, ?_⟩
    intro x hx
    rcases (by simpa using hx : x = S.a i ∨ x = S.a j) with rfl | rfl
    exacts [S.mem_carrier i, S.mem_carrier j]
end NUS.MinimalNUS
