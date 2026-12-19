-- Prove2me | solution 1 for CVQKD.Discrete.joint_filter_cost
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:39:11.141857+00:00
-- url     : https://prove2.me/submissions/0ae84ddf-a714-4448-b326-f1b3067bc8ed

import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_43.hex_f0.Def_CVQKD_Discrete_Covariance_Laplace
import Definitions.hex_f6.hex_ec.Def_CVQKD_Discrete_Covariance_Moment
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_da.hex_1e.Def_CVQKD_Discrete_Covariance_Summation
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_62.hex_b9.Thm_CVQKD_Components_finiteConditionalColumn_gram
import Theorems.hex_94.hex_ea.Thm_CVQKD_Components_finiteConditionalColumn_hasSum
import Theorems.hex_29.hex_c0.Thm_CVQKD_Components_finiteUnconditionalColumn_gram
import Theorems.hex_2a.hex_59.Thm_CVQKD_Components_finiteUnconditionalColumn_hasSum
import Theorems.hex_6d.hex_ec.Thm_CVQKD_Components_gaussianDensity_record_product
import Theorems.hex_db.hex_88.Thm_CVQKD_Discrete_block_cost
import Theorems.hex_cd.hex_61.Thm_CVQKD_Discrete_column_majorant
import Theorems.hex_82.hex_e6.Thm_CVQKD_Discrete_jointMoment_nonneg
import Theorems.hex_ff.hex_79.Thm_CVQKD_Discrete_oneMoment_gaussian
import Theorems.hex_b0.hex_d9.Thm_CVQKD_Discrete_window_facts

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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

include hΛ in
private theorem block_moment {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1)
    (ht : conditionalRatio Λ ^ x ≤ r) (y : Outcome n) :
    (∏ i, oneMoment Λ x (recordCopy n y i)) ≤
      ENNReal.ofReal ((jointMoment Λ x r)^n) *
        ENNReal.ofReal (gaussianDensity n (windowVar Λ x r) y) := by
  have hv : 0 < windowVar Λ x r := inv_pos.mpr (window_facts hΛ hr hr' hx).2.1
  have hp := jointMoment_nonneg hΛ hr hr' hx
  refine le_trans (Finset.prod_le_prod' (fun i _ =>
    oneMoment_gaussian hΛ hr hr' hx ht (recordCopy n y i))) ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const, Finset.card_univ,Fintype.card_fin,
    ENNReal.ofReal_pow hp, gaussianDensity_record_product,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (gaussianDensity_strictPositive 1 hv _).le)]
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
include hΛ hn

theorem solution {K : Type*} (d : HilbertBasis K ℂ (Space (Fin n)))
    {R x r : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hx' : x < 1) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : conditionalRatio Λ ^ x ≤ r) :
    filterCost hn hΛ hR d ≤ ENNReal.ofReal (R^(-x) * (jointMoment Λ x r)^n) := by
  refine le_trans (column_majorant hΛ hn d hR hx (by linarith)
    (finiteUnconditionalWeight n Λ) (finiteUnconditionalColumn n Λ)
    (finiteConditionalWeight n Λ) (finiteConditionalColumn n Λ)
    (finiteUnconditionalWeight_nonneg n Λ hΛ) (finiteConditionalWeight_nonneg n Λ hΛ)
    (fun i j => by rw [finiteUnconditionalColumn_gram n Λ hΛ]; by_cases hi : i = j <;> simp [hi])
    (fun y i j => by rw [finiteConditionalColumn_gram n Λ hΛ]; by_cases hi : i = j <;> simp [hi])
    (finiteUnconditionalColumn_hasSum n hn Λ hΛ) (finiteConditionalColumn_hasSum n hn Λ hΛ)) ?_
  have hv : 0 < windowVar Λ x r := inv_pos.mpr (window_facts hΛ hr hr' hx').2.1
  have hg : (∫⁻ y : Outcome n, ENNReal.ofReal (gaussianDensity n (windowVar Λ x r) y)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianDensity n hv)
      (Eventually.of_forall (fun y => (gaussianDensity_strictPositive n hv y).le)),
      integral_gaussianDensity n hv,ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),← mul_one (ENNReal.ofReal _ * _),
    ← hg,← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro y
  dsimp only
  rw [block_cost hΛ hR, mul_assoc]
  exact mul_le_mul' le_rfl (block_moment hΛ hr hr' hx' ht y)
