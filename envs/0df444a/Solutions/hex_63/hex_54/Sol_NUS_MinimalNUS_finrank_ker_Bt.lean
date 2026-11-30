-- Prove2me | solution 1 for NUS.MinimalNUS.finrank_ker_Bt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:10:49.945645+00:00
-- url     : https://prove2.me/submissions/f6c1e640-8046-4d93-a41a-52328bbef4c2

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Theorems.hex_1e.hex_ee.Thm_NUS_MinimalNUS_Bt_rank

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
variable [Fact p.Prime]
namespace NUS.MinimalNUS
theorem _root_.solution :
    Module.finrank (ZMod p) (LinearMap.ker (Bt S).mulVecLin) = n - 2 := by
  have hn := S.two_le
  have hrn := LinearMap.finrank_range_add_finrank_ker (Bt S).mulVecLin
  rw [Module.finrank_pi] at hrn
  have hr : Module.finrank (ZMod p) (LinearMap.range (Bt S).mulVecLin) = 2 := by
    have := Bt_rank S
    rw [Matrix.rank] at this
    exact this
  rw [hr] at hrn
  simp only [Fintype.card_fin] at hrn
  omega
end NUS.MinimalNUS
