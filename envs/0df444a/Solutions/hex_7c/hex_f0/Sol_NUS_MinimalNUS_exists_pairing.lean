-- Prove2me | solution 1 for NUS.MinimalNUS.exists_pairing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:15:55.647704+00:00
-- url     : https://prove2.me/submissions/f9b6f81b-f191-462c-8ec9-6e9a14a4fc6e

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Theorems.hex_38.hex_cc.Thm_NUS_MinimalNUS_exists_mate
import Theorems.hex_9e.hex_52.Thm_NUS_exists_fiberwise_derangement


set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
namespace NUS.MinimalNUS
theorem _root_.solution : Nonempty S.Pairing := by
  obtain ⟨π, hfib, hne⟩ := exists_fiberwise_derangement S.sumMap fun t => by
    obtain ⟨t', h1, h2⟩ := S.exists_mate t
    exact ⟨t', h1, h2⟩
  exact ⟨⟨π, hfib, hne⟩⟩
end NUS.MinimalNUS
