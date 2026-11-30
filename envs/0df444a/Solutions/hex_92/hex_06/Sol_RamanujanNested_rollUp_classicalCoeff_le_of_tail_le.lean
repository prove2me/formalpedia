-- Prove2me | solution 1 for RamanujanNested.rollUp_classicalCoeff_le_of_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:27:33.433271+00:00
-- url     : https://prove2.me/submissions/2cf4e3e0-fa17-4509-9ab5-d6fc86066cf6

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Mathlib
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Theorems.hex_98.hex_33.Thm_RamanujanNested_rollUp_classicalCoeff_hits_target
public import Theorems.hex_10.hex_2a.Thm_RamanujanNested_rollUp_mono_seed


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {N T : ℝ} (hN : 2 ≤ N) (d : ℕ)
    (hT : T ≤ N + (d : ℝ)) :
    rollUp (classicalCoeff N) T d ≤ N := by
  have hnonneg : ∀ k, 0 ≤ classicalCoeff N k := fun k => by
    unfold classicalCoeff
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hmono := rollUp_mono_seed d (classicalCoeff N) hnonneg T (N + (d : ℝ)) hT
  rwa [rollUp_classicalCoeff_hits_target d N (by linarith)] at hmono
end RamanujanNested
