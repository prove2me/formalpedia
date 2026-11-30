-- Prove2me | solution 1 for sq_le_of_quadratic_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:16.761975+00:00
-- url     : https://prove2.me/submissions/daa0ed8a-e2b9-42dc-9f21-0fb4fb799269

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {a b c : ℝ} (hc : 0 ≤ c) (h : ∀ s : ℝ, 0 ≤ a + 2 * b * s + c * s ^ 2) :
    b ^ 2 ≤ a * c := by
  rcases hc.lt_or_eq with hc | hc
  · have := h (-b / c)
    have e : a + 2 * b * (-b / c) + c * (-b / c) ^ 2 = a - b ^ 2 / c := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hc] at this
    linarith
  · subst hc
    by_contra hb
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    have := h (-(a + 1) / (2 * b))
    have e : a + 2 * b * (-(a + 1) / (2 * b)) + 0 * (-(a + 1) / (2 * b)) ^ 2 = -1 := by
      field_simp; ring
    rw [e] at this; linarith
