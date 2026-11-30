-- Prove2me | solution 1 for SoberonConvexBody.abs_measureReal_inter_sub_le_symmDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:06:52.419029+00:00
-- url     : https://prove2.me/submissions/4dd10c04-06b0-4a25-88e6-52979db60ff0

import Mathlib
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution
    (μ : Measure E4) {A B C : Set E4}
    (hA : μ A ≠ ⊤) (hB : μ B ≠ ⊤)
    (hSD : μ (symmDiff A B) ≠ ⊤) :
    |μ.real (C ∩ A) - μ.real (C ∩ B)| ≤ μ.real (symmDiff A B) := by
  have hCA : μ (C ∩ A) ≠ ⊤ := by
    have hle : μ (C ∩ A) ≤ μ A := measure_mono inter_subset_right
    exact ne_of_lt (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hA))
  have hCB : μ (C ∩ B) ≠ ⊤ := by
    have hle : μ (C ∩ B) ≤ μ B := measure_mono inter_subset_right
    exact ne_of_lt (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hB))
  have hAB : (C ∩ A) \ (C ∩ B) ⊆ symmDiff A B := by
    intro x hx
    rw [Set.mem_symmDiff]
    exact Or.inl ⟨hx.1.2, fun hxB => hx.2 ⟨hx.1.1, hxB⟩⟩
  have hBA : (C ∩ B) \ (C ∩ A) ⊆ symmDiff A B := by
    intro x hx
    rw [Set.mem_symmDiff]
    exact Or.inr ⟨hx.1.2, fun hxA => hx.2 ⟨hx.1.1, hxA⟩⟩
  have hup : μ.real (C ∩ A) - μ.real (C ∩ B) ≤ μ.real (symmDiff A B) :=
    (le_measureReal_sdiff (s₁ := C ∩ A) (s₂ := C ∩ B) hCB).trans
      (measureReal_mono hAB hSD)
  have hlo : μ.real (C ∩ B) - μ.real (C ∩ A) ≤ μ.real (symmDiff A B) :=
    (le_measureReal_sdiff (s₁ := C ∩ B) (s₂ := C ∩ A) hCA).trans
      (measureReal_mono hBA hSD)
  rw [abs_le]
  constructor <;> linarith
end SoberonConvexBody
