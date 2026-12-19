-- Prove2me | solution 1 for CVQKD.Discrete.physical_shift
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:37:49.059376+00:00
-- url     : https://prove2.me/submissions/142c76ed-37cb-4a93-8ede-b933b6bd1301

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_e8.hex_2f.Def_CVQKD_Discrete_Correction_Shift
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_ca.hex_06.Def_CVQKD_Discrete_Covariance_Security
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Theorems.hex_e9.hex_92.Thm_CVQKD_Components_unconditional_squeezedCoeffA
import Theorems.hex_ba.hex_45.Thm_CVQKD_Components_unconditional_squeezedCoeffZ

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

private theorem shift_ratio {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1)
    {w : ℂ} (hw : ‖w‖ < 1) :
    squeezedThermalCoeffZ a b w / (↑(1-squeezedThermalCoeffA a b w : ℝ) : ℂ) =
      optShift a b w := by
  have hg := squeezedThermalGap_pos ha ha' hb hb' hw
  have hp := modeGap_pos ha ha' hb' (sq_nonneg ‖w‖)
  have he : 1 - squeezedThermalCoeffA a b w =
      modeGap a b (‖w‖^2) / squeezedThermalGap a b w := by
    unfold squeezedThermalCoeffA
    field_simp
    unfold squeezedThermalGap modeGap
    ring
  rw [he,squeezedThermalCoeffZ,optShift,Complex.ofReal_div,Complex.ofReal_div]
  have hg' := Complex.ofReal_ne_zero.mpr hg.ne'
  have hp' := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
include hΛ

theorem solution :
    let a := unconditionalFirstRatio Λ
    let b := unconditionalSecondRatio Λ
    let w := unconditionalSqueezing Λ
    conditionalRatio Λ = condRatio a b (‖w‖^2) ∧ drift Λ = optShift a b w := by
  let a := unconditionalFirstRatio Λ
  let b := unconditionalSecondRatio Λ
  let w := unconditionalSqueezing Λ
  have he : conditionalRatio Λ = squeezedThermalCoeffA a b w := by
    rw [conditionalRatio_eq_precision Λ hΛ]
    exact (unconditional_squeezedCoeffA Λ hΛ).symm
  refine ⟨he,?_⟩
  have hs := shift_ratio (unconditionalFirstRatio_nonneg Λ hΛ) (unconditionalFirstRatio_lt_one Λ hΛ)
    (unconditionalSecondRatio_nonneg Λ hΛ) (unconditionalSecondRatio_lt_one Λ hΛ)
    (unconditionalSqueezing_norm_lt_one Λ hΛ)
  rw [unconditional_squeezedCoeffZ Λ hΛ,unconditional_squeezedCoeffA Λ hΛ,sub_sub_cancel] at hs
  exact (conditionalShift_eq_precision Λ hΛ).trans hs
