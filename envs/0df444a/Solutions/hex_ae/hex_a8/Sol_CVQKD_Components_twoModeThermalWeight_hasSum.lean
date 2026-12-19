-- Prove2me | solution 1 for CVQKD.Components.twoModeThermalWeight_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:26.361626+00:00
-- url     : https://prove2.me/submissions/733c8045-13f5-4ea2-baf9-12889a3d327d

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal

noncomputable section

/-! The literal full two-mode thermal diagonal and its coherent-vector action.
All series converge in the existing genuine trace norm, including zero ratios. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

theorem solution {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) :
    HasSum (twoModeThermalWeight r₁ r₂) 1 := by
  have h₁ := thermalWeight_hasSum h₁₀ h₁₁
  have h₂ := thermalWeight_hasSum h₂₀ h₂₁
  have hs := h₁.summable.mul_of_nonneg h₂.summable
    (thermalWeight_nonneg h₁₀ h₁₁) (thermalWeight_nonneg h₂₀ h₂₁)
  change HasSum (fun k => twoModeThermalWeight r₁ r₂ k) 1
  simp_rw [twoModeThermalWeight_eq]
  simpa only [one_mul] using h₁.mul h₂ hs
