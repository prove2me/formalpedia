-- Prove2me | solution 1 for MoserTardos.Pseudorandom.pProb_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:16:12.041346+00:00
-- url     : https://prove2.me/submissions/06924857-7e96-4a0a-b159-63939052c166

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Theorems.hex_56.hex_fe.Thm_MoserTardos_Pseudorandom_pE_equiv

set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α]
namespace Pseudorandom
theorem _root_.solution (e : ι ≃ κ) (P : ι → α → ℝ) (S : (ι → α) → Prop) :
    pProb P S = pProb (fun j => P (e.symm j)) (fun ω' => S (ω' ∘ e)) := by
  classical
  unfold pProb
  rw [pE_equiv e]
end Pseudorandom
