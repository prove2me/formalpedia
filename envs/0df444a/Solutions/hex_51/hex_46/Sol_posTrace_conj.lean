-- Prove2me | solution 1 for posTrace_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:48:02.108315+00:00
-- url     : https://prove2.me/submissions/8e2cc42d-2b15-404b-8cfb-9b06d3c8b591

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_66.hex_89.Thm_posTrace_conj_le
public import Theorems.hex_f8.hex_0d.Thm_conj_conj_star

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {M : E →L[ℂ] E} (hM : M ∈ unitary (E →L[ℂ] E)) (A : E →L[ℂ] E) :
    posTrace (M * A * star M) = posTrace A := by
  refine le_antisymm (posTrace_conj_le hM A) ?_
  have := posTrace_conj_le (Unitary.star_mem hM) (M * A * star M)
  rwa [conj_conj_star hM] at this
