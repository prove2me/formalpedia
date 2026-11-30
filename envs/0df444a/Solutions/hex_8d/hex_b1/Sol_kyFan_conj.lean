-- Prove2me | solution 1 for kyFan_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:48:52.077742+00:00
-- url     : https://prove2.me/submissions/e864ecc8-8952-4667-9f2f-ed07417045c0

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_dc.hex_e5.Thm_kyFan_conj_le
public import Theorems.hex_f8.hex_0d.Thm_conj_conj_star

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {M : E →L[ℂ] E} (hM : M ∈ unitary (E →L[ℂ] E)) (m : ℕ) (A : E →L[ℂ] E) :
    kyFan m (M * A * star M) = kyFan m A := by
  refine le_antisymm (kyFan_conj_le hM m A) ?_
  have := kyFan_conj_le (Unitary.star_mem hM) m (M * A * star M)
  rwa [conj_conj_star hM] at this
