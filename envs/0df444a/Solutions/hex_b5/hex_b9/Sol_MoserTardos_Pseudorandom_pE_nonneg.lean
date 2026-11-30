-- Prove2me | solution 1 for MoserTardos.Pseudorandom.pE_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:49:08.678496+00:00
-- url     : https://prove2.me/submissions/33c75f29-b33f-4352-9170-7d8b5528b9b7

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Theorems.hex_8a.hex_1a.Thm_MoserTardos_Pseudorandom_pE_const
public import Theorems.hex_9b.hex_97.Thm_MoserTardos_Pseudorandom_pE_mono

set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}
namespace Pseudorandom
theorem _root_.solution (hP : IsPMF P) {f : (ι → α) → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ pE P f := by
  have := pE_mono hP (f := fun _ => (0 : ℝ)) h
  rwa [pE_const hP] at this
end Pseudorandom
