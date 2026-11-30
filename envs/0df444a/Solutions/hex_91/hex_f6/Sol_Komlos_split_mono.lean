-- Prove2me | solution 1 for Komlos.split_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:02:54.86874+00:00
-- url     : https://prove2.me/submissions/95018a43-22f5-4023-b87c-c083e848660a

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
variable [AddCommGroup E] [Module ℝ E]
omit [Module ℝ E]
namespace Komlos
theorem _root_.solution (v : E) {P Q : E →₀ ℝ} (h : P ≤ Q) : split v P ≤ split v Q := by
  rw [Finsupp.le_def]
  rintro ⟨x, b⟩
  rcases eq_or_ne b 0 with rfl | h0
  · rw [split_apply_zero, split_apply_zero]
    gcongr <;> exact Finsupp.le_def.1 h _
  rcases eq_or_ne b 1 with rfl | h1
  · rw [split_apply_one, split_apply_one]
    gcongr <;> exact Finsupp.le_def.1 h _
  · rw [split_apply_of_ne _ _ h0 h1, split_apply_of_ne _ _ h0 h1]
end Komlos
