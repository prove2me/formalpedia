-- Prove2me | solution 1 for CVQKD.Discrete.product_cost
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:37:06.593379+00:00
-- url     : https://prove2.me/submissions/7b82e86c-672a-4ed9-a62d-e01e1f915e78

import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_f6.hex_ec.Def_CVQKD_Discrete_Covariance_Moment
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_03.hex_b4.Def_CVQKD_Discrete_Covariance_Weight
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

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

private theorem power_finite_product {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (x : ℝ) :
    (∏ i, p i)^x = ∏ i, (p i)^x := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,
      Real.mul_rpow (hp _) (Finset.prod_nonneg (fun _ _ => hp _)),ih]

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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
include hΛ

theorem solution {R : ℝ} (hR : 0 < R) (x : ℝ) (y : Outcome n)
    (k : Fin n → ℕ × ℕ) (j : Fin n → ℕ) :
    columnMoment R x (finiteUnconditionalWeight n Λ) (finiteUnconditionalColumn n Λ)
      (finiteConditionalWeight n Λ) (finiteConditionalColumn n Λ y) k j =
    R^(-x) * ∏ i, oneCost Λ x (recordCopy n y i) (k i) (j i) := by
  let p := fun i => unconditionalWeight Λ (k i)
  let q := fun i => thermalWeight (conditionalRatio Λ) (j i)
  have hp (i) : 0 ≤ p i := unconditionalWeight_nonneg Λ hΛ (k i)
  have hq (i) : 0 ≤ q i := thermalWeight_nonneg (conditionalRatio_nonneg Λ hΛ)
    (conditionalRatio_lt_one Λ hΛ) (j i)
  have he : ((∏ i, q i) / (R * ∏ i, p i))^x = R^(-x) * ∏ i, (q i / (1*p i))^x := by
    have hu : (∏ i, q i) / (R * ∏ i, p i) =
        R⁻¹ * ∏ i, (q i / (1*p i)) := by
      simp only [one_mul,Finset.prod_div_distrib]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    have ht (i) : 0 ≤ q i / (1 * p i) := div_nonneg (hq i) (by simpa using hp i)
    rw [hu,Real.mul_rpow (by positivity) (Finset.prod_nonneg (fun i _ => ht i)),
      Real.inv_rpow hR.le, Real.rpow_neg hR.le, power_finite_product _ ht]
  unfold columnMoment finiteUnconditionalWeight finiteConditionalWeight
    finiteConditionalColumn finiteUnconditionalColumn productEveColumn
  rw [copyProduct_inner,norm_prod,← Finset.prod_pow,he]
  simp only [oneCost, columnMoment,Finset.prod_mul_distrib, Finset.prod_div_distrib,p,q]
  ring
