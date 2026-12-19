-- Prove2me | solution 1 for CVQKD.Discrete.warm_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:35:01.805227+00:00
-- url     : https://prove2.me/submissions/c45c2924-2e5a-471a-99f4-f3b76de09b11

import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_e7.hex_b8.Def_CVQKD_Components_Squeezing
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
import Definitions.hex_21.hex_1d.Def_CVQKD_Discrete_Covariance_Slice
import Definitions.hex_31.hex_0b.Def_CVQKD_Discrete_Covariance_Warm
import Definitions.hex_03.hex_b4.Def_CVQKD_Discrete_Covariance_Weight
import Definitions.hex_7c.hex_0e.Def_CVQKD_Discrete_Covariance_Window
import Definitions.hex_d8.hex_d5.Def_CVQKD_Discrete_Moment_Thermal
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_54.hex_61.Thm_CVQKD_Components_squeezedThermalOperator_kernel
import Theorems.hex_58.hex_63.Thm_CVQKD_Components_twoModeThermalOperator_eigen
import Theorems.hex_d6.hex_aa.Thm_CVQKD_Discrete_unitary_eigen_sum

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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

private theorem squeezed_warm {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1)
    {w : ℂ} (hw : ‖w‖ < 1) (k : ℕ × ℕ) :
    let S := squeezing w hw
    operator (squeezedThermalOperator a b w hw) (S (twoModeBasis k)) =
      (twoModeThermalWeight a b k : ℂ) • S (twoModeBasis k) := by
  intro S
  rw [squeezedThermalOperator_apply]
  change S (operator (twoModeThermalOperator a b)
    ((S : Space (ABModes 1) →L[ℂ] Space (ABModes 1)).adjoint (S (twoModeBasis k)))) = _
  rw [S.adjoint_eq_symm]
  change S (operator (twoModeThermalOperator a b) (S.symm (S (twoModeBasis k)))) = _
  rw [S.symm_apply_apply,twoModeThermalOperator_eigen ha ha' hb hb',map_smul]

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

include hΛ in
private theorem warm_weights {x : ℝ} (hx : x < 1) (k : ℕ × ℕ) :
    (unconditionalWeight Λ k)^(1-x) =
      marginalPower 1 Λ (1-x) * twoModeThermalWeight (warmFirst Λ x) (warmSecond Λ x) k := by
  have h := unconditionalFirstRatio_nonneg Λ hΛ
  have h' := unconditionalFirstRatio_lt_one Λ hΛ
  have g := unconditionalSecondRatio_nonneg Λ hΛ
  have g' := unconditionalSecondRatio_lt_one Λ hΛ
  rw [unconditionalWeight,twoModeThermalWeight_eq,Real.mul_rpow
    (thermalWeight_nonneg h h' _) (thermalWeight_nonneg g g' _),scale_thermal h h' (sub_pos.mpr hx),
    scale_thermal g g' (sub_pos.mpr hx),twoModeThermalWeight_eq,marginalPower,pow_one,
    warmFirst,warmSecond]
  ring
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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
include hΛ

theorem solution {x : ℝ} (hx : x < 1) (z : ℂ) (y : Outcome 1) :
    let u := (z,conj (y 0))
    HasSum (weightedKernel Λ x z y)
      (marginalPower 1 Λ (1-x) * (squeezedThermalKernel (warmFirst Λ x) (warmSecond Λ x)
        (unconditionalSqueezing Λ) u u).re) := by
  intro u
  have ha := unconditionalFirstRatio_nonneg Λ hΛ
  have ha' := unconditionalFirstRatio_lt_one Λ hΛ
  have hb := unconditionalSecondRatio_nonneg Λ hΛ
  have hb' := unconditionalSecondRatio_lt_one Λ hΛ
  have hw := unconditionalSqueezing_norm_lt_one Λ hΛ
  have ht := sub_pos.mpr hx
  have a : 0 ≤ warmFirst Λ x := Real.rpow_nonneg ha _
  have b : 0 ≤ warmSecond Λ x := Real.rpow_nonneg hb _
  have a' : warmFirst Λ x < 1 := Real.rpow_lt_one ha ha' ht
  have b' : warmSecond Λ x < 1 := Real.rpow_lt_one hb hb' ht
  rw [← squeezedThermalOperator_kernel a a' b b' hw]
  have hs := unitary_eigen_sum twoModeBasis (squeezing _ hw)
    (operator (squeezedThermalOperator _ _ _ hw))
    (twoModeThermalWeight (warmFirst Λ x) (warmSecond Λ x))
    (squeezed_warm a a' b b' hw) (twoModeCoherent u)
  refine (hs.mul_left (marginalPower 1 Λ (1-x))).congr_fun fun k => ?_
  dsimp only [weightedKernel]
  rw [warm_weights hΛ hx, mul_assoc]
  rfl
