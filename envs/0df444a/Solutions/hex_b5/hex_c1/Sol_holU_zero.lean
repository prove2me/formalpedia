-- Prove2me | solution 1 for holU_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:49.40705+00:00
-- url     : https://prove2.me/submissions/bbc98d10-5c83-45d4-b037-f2244acf60ff

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_c7.hex_76.Thm_holR_spec
public import Theorems.hex_9b.hex_db.Thm_holW_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}
theorem _root_.solution {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hseg : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) ∈ U) :
    holV F k 0 = 1 ∧ holH F k 0 = 1 ∧ holU F k 0 = 1 := by
  have hV : holV F k 0 = 1 := holW_zero k ⟨by positivity, le_rfl⟩
  have hR : holR F k 0 = 1 := (holR_spec k hU hF hseg).1
  have hH : holH F k 0 = 1 := by simp [holH, hV, hR]
  exact ⟨hV, hH, by simp [holU, hH]⟩
