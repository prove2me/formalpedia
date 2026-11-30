-- Prove2me | solution 1 for kyFan_le_posTrace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:34:58.72924+00:00
-- url     : https://prove2.me/submissions/ce259892-55c9-48d9-94c6-d70b7aaf8ede

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (m : ℕ) (A : E →L[ℂ] E) : kyFan m A ≤ posTrace A :=
  iSup_le fun n => iSup_le fun _ => le_iSup (fun n => ⨆ (v : Fin n → E)
    (_ : Orthonormal ℂ v), diagSum A v) n
