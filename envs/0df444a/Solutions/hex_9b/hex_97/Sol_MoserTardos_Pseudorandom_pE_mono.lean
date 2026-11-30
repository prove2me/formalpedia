-- Prove2me | solution 1 for MoserTardos.Pseudorandom.pE_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:18:57.834348+00:00
-- url     : https://prove2.me/submissions/48415388-9117-4a8a-9b7b-8708a3037864

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Theorems.hex_12.hex_a7.Thm_MoserTardos_Pseudorandom_pw_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}
namespace Pseudorandom
theorem _root_.solution (hP : IsPMF P) {f g : (ι → α) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    pE P f ≤ pE P g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (pw_nonneg hP ω)
end Pseudorandom
