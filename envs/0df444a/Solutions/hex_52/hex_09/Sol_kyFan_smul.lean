-- Prove2me | solution 1 for kyFan_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:36.497969+00:00
-- url     : https://prove2.me/submissions/5df08025-b582-4c6f-bb09-da0e04344535

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_2f.hex_d7.Thm_diagSum_smul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (m : ℕ) (c : ℝ) (hc : 0 ≤ c) (A : E →L[ℂ] E) :
    kyFan m ((c : ℂ) • A) = ENNReal.ofReal c * kyFan m A := by
  simp only [kyFan, diagSum_smul c hc, ENNReal.mul_iSup]
