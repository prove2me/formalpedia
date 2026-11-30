-- Prove2me | solution 1 for UlmsTheorem.pHeight_ge_iff_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T17:58:49.282765+00:00
-- url     : https://prove2.me/submissions/31b44b6d-bacb-40ee-a84c-ae80b5a0bfa7

module
public import Mathlib.Data.ENat.Lattice
public import Definitions.hex_e5.hex_0a.Def_LeanPool_UlmsTheorem_PGroups_UlmSubgroups
public import Mathlib.Algebra.Module.NatInt
public import Definitions.hex_12.hex_4b.Def_LeanPool_UlmsTheorem_PGroups_Heights
public import Theorems.hex_c1.hex_1e.Thm_UlmsTheorem_pHeight_ge_iff

set_option autoImplicit true
@[expose] public section
public section
open UlmsTheorem
variable (p : ℕ)
variable {G : Type*} [AddCommGroup G]
namespace UlmsTheorem
theorem _root_.solution (x : G) (n : ℕ) :
    (n : ℕ∞) ≤ pHeight p x ↔ x ∈ pPow p n := by
  rw [pHeight_ge_iff, pPow_mem_iff]
end UlmsTheorem
