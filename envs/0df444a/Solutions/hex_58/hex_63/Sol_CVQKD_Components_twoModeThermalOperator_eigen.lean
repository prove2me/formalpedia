-- Prove2me | solution 1 for CVQKD.Components.twoModeThermalOperator_eigen
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:04.665591+00:00
-- url     : https://prove2.me/submissions/dbe2ba0d-9701-4af0-a0ac-b55a38cd51c4

import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_ae.hex_a8.Thm_CVQKD_Components_twoModeThermalWeight_hasSum
import Theorems.hex_1e.hex_86.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_count_hasSum

noncomputable section

section
/-! The literal full two-mode thermal diagonal and its coherent-vector action.
All series converge in the existing genuine trace norm, including zero ratios. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

private theorem twoModeThermalTerm_integrable {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) :
    Integrable (twoModeThermalTerm r₁ r₂) Measure.count := by
  apply integrable_count_iff.mpr
  have he (k : ℕ × ℕ) : ‖twoModeThermalTerm r₁ r₂ k‖ = twoModeThermalWeight r₁ r₂ k := by
    change traceNorm _ = _
    rw [(twoModeThermalTerm_positive h₁₀ h₁₁ h₂₀ h₂₁ k).traceNorm_eq,
      twoModeThermalTerm_trace]
  simpa only [he] using (twoModeThermalWeight_hasSum h₁₀ h₁₁ h₂₀ h₂₁).summable

private theorem twoModeThermalOperator_hasSum {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) :
    HasSum (twoModeThermalTerm r₁ r₂) (twoModeThermalOperator r₁ r₂) :=
  densityIntegral_count_hasSum (twoModeThermalTerm_integrable h₁₀ h₁₁ h₂₀ h₂₁)
    (twoModeThermalTerm_positive h₁₀ h₁₁ h₂₀ h₂₁)
end CVQKD.Components
end

/-! The literal full two-mode thermal diagonal and its coherent-vector action.
All series converge in the existing genuine trace norm, including zero ratios. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

theorem solution {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) (k : ℕ × ℕ) :
    operator (twoModeThermalOperator r₁ r₂) (twoModeBasis k) =
      (twoModeThermalWeight r₁ r₂ k : ℂ) • twoModeBasis k := by
  have h := (ContinuousLinearMap.apply ℂ (Space (ABModes 1)) (twoModeBasis k)).hasSum
    ((operatorCLM (H := Space (ABModes 1))).hasSum
      (twoModeThermalOperator_hasSum h₁₀ h₁₁ h₂₀ h₂₁))
  change HasSum (fun j => operator (twoModeThermalTerm r₁ r₂ j) (twoModeBasis k)) _ at h
  have he (j : ℕ × ℕ) : operator (twoModeThermalTerm r₁ r₂ j) (twoModeBasis k) =
      if j = k then (twoModeThermalWeight r₁ r₂ k : ℂ) • twoModeBasis k else 0 := by
    rw [twoModeThermalTerm, map_smul, rankOneHermitian_operator, smul_apply,
      rankOne_apply, twoModeBasis_inner]
    by_cases hj : j = k
    · subst j; simp
    · simp [hj]
  simp only [he] at h
  exact h.unique (hasSum_ite_eq k _)
