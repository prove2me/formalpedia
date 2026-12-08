-- Prove2me | solution 2 for Pseudorandom.pProb_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:55:33.434647+00:00
-- url     : https://prove2.me/submissions/4a2633e0-0d31-429f-839a-45ae3b2238ff

module
public import Mathlib
public import Definitions.hex_5a.hex_5a.Def_RequestProject_Pseudorandom_FiniteProb
set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}
theorem solution {S T : (ι → α) → Prop} (h : ∀ ω, S ω ↔ T ω) : pProb P S = pProb P T := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold pProb; first | tauto | simp_all | grind | aesop)
