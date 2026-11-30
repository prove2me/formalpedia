-- Prove2me | solution 1 for NUS.LiveBlocks.disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:18:56.641261+00:00
-- url     : https://prove2.me/submissions/98aec5aa-1bcb-4cf5-9ae3-aeedaa1cf2f9

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace LiveBlocks
theorem _root_.solution {n : ℕ} {V : Type*} [DecidableEq V]
    (B : LiveBlocks n V) {i j : V} (hij : i ≠ j) : Disjoint (B.block i) (B.block j) := by
  rw [Finset.disjoint_left]
  intro a hai haj
  have hi := (B.mem_block_iff a i).mp hai
  have hj := (B.mem_block_iff a j).mp haj
  exact hij (Option.some.inj (hi.symm.trans hj))
end LiveBlocks
end NUS
