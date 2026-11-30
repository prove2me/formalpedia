-- Prove2me | solution 1 for lipschitzWith_kyFan_toReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:07.732691+00:00
-- url     : https://prove2.me/submissions/fde6b9eb-0389-4574-b70f-4e7bc3830ec8

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_50.hex_a6.Thm_kyFan_le_add_norm
public import Theorems.hex_e0.hex_8f.Thm_kyFan_ne_top

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (m : ℕ) :
    LipschitzWith (m : ℝ≥0) (fun A : E →L[ℂ] E => (kyFan m A).toReal) := by
  refine LipschitzWith.of_le_add_mul _ fun A B => ?_
  have h := kyFan_le_add_norm m A B
  rw [← ENNReal.ofReal_toReal (kyFan_ne_top m B), ← ENNReal.ofReal_add ENNReal.toReal_nonneg
    (by positivity)] at h
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) h
  simpa [dist_eq_norm] using this
