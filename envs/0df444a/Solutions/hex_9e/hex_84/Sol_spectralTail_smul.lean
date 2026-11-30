-- Prove2me | solution 1 for spectralTail_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:46:52.695841+00:00
-- url     : https://prove2.me/submissions/db5e3f10-59b1-4878-ad19-b9952a3e8098

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_52.hex_09.Thm_kyFan_smul
public import Theorems.hex_e6.hex_27.Thm_posTrace_smul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (m : ℕ) (c : ℝ) (hc : 0 ≤ c) (A : E →L[ℂ] E) :
    spectralTail m ((c : ℂ) • A) = ENNReal.ofReal c * spectralTail m A := by
  simp only [spectralTail, kyFan_smul m c hc, posTrace_smul c hc, ENNReal.mul_sub
    (fun _ _ => ENNReal.ofReal_ne_top)]
