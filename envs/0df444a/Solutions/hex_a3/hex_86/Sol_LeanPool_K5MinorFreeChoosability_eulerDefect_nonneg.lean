-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.eulerDefect_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:06:37.561179+00:00
-- url     : https://prove2.me/submissions/d783b1af-df1f-4d17-8033-b4ec1d91a0ef

module
public import Definitions.hex_35.hex_c4.Def_LeanPool_K5MinorFreeChoosability_Planar_Orbits
public import Definitions.hex_d5.hex_17.Def_LeanPool_K5MinorFreeChoosability_Planar_Hypermap
public import Theorems.hex_62.hex_30.Thm_LeanPool_K5MinorFreeChoosability_eulerDefect_mul_swap_right
public import Theorems.hex_ff.hex_3f.Thm_LeanPool_K5MinorFreeChoosability_eulerDefect_one_right
public import Theorems.hex_8d.hex_9d.Thm_LeanPool_K5MinorFreeChoosability_cycleCount_le_card
public import Theorems.hex_33.hex_44.Thm_LeanPool_K5MinorFreeChoosability_cycleCount_mul_swap_of_sameCycle


set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {D : Type*}
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution [Finite D] (σ α : Perm D) : 0 ≤ eulerDefect σ α := by
  classical
  induction hm : Nat.card D - cycleCount α using Nat.strong_induction_on generalizing α with
  | _ m ih =>
  by_cases hα : α = 1
  · subst hα
    rw [eulerDefect_one_right]
  · obtain ⟨z, hz⟩ : ∃ z, α z ≠ z := by
      by_contra hcon
      push Not at hcon
      exact hα (Equiv.ext hcon)
    have hs : SameCycle α z (α z) := ⟨1, by simp⟩
    have hc := cycleCount_mul_swap_of_sameCycle (Ne.symm hz) hs
    have hle := cycleCount_le_card (α * swap z (α z))
    have h1 := ih (Nat.card D - cycleCount (α * swap z (α z))) (by omega) _ rfl
    exact h1.trans (eulerDefect_mul_swap_right (Ne.symm hz) hs)
end LeanPool.K5MinorFreeChoosability
