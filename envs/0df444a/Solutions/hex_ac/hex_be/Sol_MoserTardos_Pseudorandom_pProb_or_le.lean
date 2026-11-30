-- Prove2me | solution 1 for MoserTardos.Pseudorandom.pProb_or_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:19:52.410104+00:00
-- url     : https://prove2.me/submissions/57d3a4ea-e051-418a-ad6f-2b54b8c197d2

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Theorems.hex_6f.hex_5d.Thm_MoserTardos_Pseudorandom_pE_add
public import Theorems.hex_9b.hex_97.Thm_MoserTardos_Pseudorandom_pE_mono

set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}
namespace Pseudorandom
theorem _root_.solution (hP : IsPMF P) (S T : (ι → α) → Prop) :
    pProb P (fun ω => S ω ∨ T ω) ≤ pProb P S + pProb P T := by
  classical
  unfold pProb
  rw [← pE_add]
  refine pE_mono hP fun ω => ?_
  by_cases hs : S ω <;> by_cases ht : T ω <;> simp [hs, ht]
end Pseudorandom
