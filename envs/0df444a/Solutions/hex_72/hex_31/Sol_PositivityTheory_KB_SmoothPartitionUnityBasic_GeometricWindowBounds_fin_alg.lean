-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds.fin_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:34:18.392933+00:00
-- url     : https://prove2.me/submissions/c240a3c2-d28e-42b6-8882-16d462fdaa9c

import Mathlib
import Definitions.hex_78.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GeomQuarter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds
theorem _root_.solution {δ A R μh lh ld c Cm E D1 D2 : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hc : 0 < c)
    (hlh : 0 < lh) (hld : 0 < ld) (hCm : 0 ≤ Cm) (hE : 0 ≤ E) (hR : μh * A ≤ R) (hμ : c * ld ≤ μh)
    (h1 : |D1| ≤ (5 / 4 * Cm + 1) * δ * (μh * A)) (h2 : |D2| ≤ 4 / 3 * (E * δ * A) / (3 / 16 * lh)) :
    |D1 + D2| ≤ ((5 / 4 * Cm + 1) + 64 / 9 * E / c) * (1 + (lh * ld)⁻¹) * δ * R := by
  have hμ0 : 0 ≤ μh := (mul_pos hc hld).le.trans hμ
  have hR0 : 0 ≤ R := (mul_nonneg hμ0 hA).trans hR
  have hAR : A ≤ R / (c * ld) := by
    rw [le_div_iff₀ (mul_pos hc hld)]
    calc A * (c * ld) = (c * ld) * A := by ring
      _ ≤ μh * A := mul_le_mul_of_nonneg_right hμ hA
      _ ≤ R := hR
  have hlh0 : lh ≠ 0 := hlh.ne'
  have hld0 : ld ≠ 0 := hld.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have e2 : 4 / 3 * (E * δ * A) / (3 / 16 * lh) = 64 / 9 * E * δ * A / lh := by
    field_simp <;> ring
  have h2' : |D2| ≤ 64 / 9 * E / c * δ * R * (lh * ld)⁻¹ := by
    rw [e2] at h2
    refine h2.trans ?_
    rw [div_le_iff₀ hlh]
    have e3 : 64 / 9 * E / c * δ * R * (lh * ld)⁻¹ * lh = 64 / 9 * E * δ * (R / (c * ld)) := by
      field_simp <;> ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left hAR (by positivity)
  have h1' : |D1| ≤ (5 / 4 * Cm + 1) * δ * R := h1.trans (mul_le_mul_of_nonneg_left hR (by positivity))
  have hP : 0 ≤ (lh * ld)⁻¹ := inv_nonneg.2 (mul_pos hlh hld).le
  have hQ : 0 ≤ 64 / 9 * E / c := by positivity
  have hS : 0 ≤ 5 / 4 * Cm + 1 := by positivity
  have hδR : 0 ≤ δ * R := mul_nonneg hδ hR0
  calc |D1 + D2| ≤ |D1| + |D2| := abs_add_le _ _
    _ ≤ (5 / 4 * Cm + 1) * δ * R + 64 / 9 * E / c * δ * R * (lh * ld)⁻¹ := add_le_add h1' h2'
    _ ≤ _ := by
        nlinarith [mul_nonneg hQ hδR, mul_nonneg hS hδR, mul_nonneg (mul_nonneg hQ hδR) hP,
          mul_nonneg (mul_nonneg hS hδR) hP]
end PositivityTheory.KB.SmoothPartitionUnityBasic.GeometricWindowBounds
