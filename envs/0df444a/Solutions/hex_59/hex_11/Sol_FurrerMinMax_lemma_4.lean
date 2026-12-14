-- Prove2me | solution 1 for FurrerMinMax.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:56.053788+00:00
-- url     : https://prove2.me/submissions/d34396b3-13a6-47f4-b78a-ca99cb74b203

import Mathlib
import Definitions.hex_ab.hex_a1.Def_FurrerMinMax_Operators

set_option autoImplicit false

open scoped ENNReal InnerProductSpace ComplexOrder
open Filter Topology FurrerMinMax

theorem solution {ι : Type*} [Countable ι] (T : ℕ → Op ι) (S : Op ι) (hT : ∀ k, 0 ≤ T k)
    (hconv : WOTTendsto T S) : 0 ≤ S := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hx : 0 ≤ ⟪S x, x⟫_ℂ := by
    rw [← inner_conj_symm, starRingEnd_apply, star_nonneg_iff]
    exact ge_of_tendsto' (hconv x x) fun k =>
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hT k)).inner_nonneg_right x
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hx
  exact ⟨Complex.ext rfl him, hre⟩
