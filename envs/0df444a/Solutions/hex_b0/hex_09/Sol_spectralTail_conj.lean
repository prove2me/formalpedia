-- Prove2me | solution 1 for spectralTail_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:46.161767+00:00
-- url     : https://prove2.me/submissions/0273ffb3-9694-4096-8591-97195af4f956

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_51.hex_46.Thm_posTrace_conj
public import Theorems.hex_8d.hex_b1.Thm_kyFan_conj

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {M : E →L[ℂ] E} (hM : M ∈ unitary (E →L[ℂ] E)) (m : ℕ)
    (A : E →L[ℂ] E) : spectralTail m (M * A * star M) = spectralTail m A := by
  simp only [spectralTail, posTrace_conj hM, kyFan_conj hM]
