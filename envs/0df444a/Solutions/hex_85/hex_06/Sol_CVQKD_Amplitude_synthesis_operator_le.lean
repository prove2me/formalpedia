-- Prove2me | solution 1 for CVQKD.Amplitude.synthesis_operator_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:10.769621+00:00
-- url     : https://prove2.me/submissions/9cc2f83c-95f5-4081-b622-0a80bbf0e702

import Definitions.hex_ef.hex_b6.Def_CVQKD_Amplitude_Fields
import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Theorems.hex_3b.hex_30.Thm_CVQKD_Continuous_integrated_sqrt_mul_le

noncomputable section

section
/-! Coherent synthesis of explicitly aligned Hilbert fields. The common
exceptional set consists of square-integrable fibers; operator order is then
proved for every vector on each such fiber. -/

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {H X Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

omit [CompleteSpace H] in
private theorem norm_integral_coefficient_sq_le {a : X → ℂ} {f : X → H}
    (ha : MemLp a 2 μ) (hf : MemLp f 2 μ) :
    ‖∫ x, a x • f x ∂μ‖ ^ 2 ≤
      (∫ x, ‖a x‖ ^ 2 ∂μ) * (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have ha2 := (memLp_two_iff_integrable_sq_norm ha.1).mp ha
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  obtain ⟨_, hcs⟩ := CVQKD.Continuous.integrated_sqrt_mul_le ha2 hf2
    (Eventually.of_forall (fun _ => sq_nonneg _))
    (Eventually.of_forall (fun _ => sq_nonneg _))
  simp only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcs
  have hn := norm_integral_le_integral_norm (fun x => a x • f x) (μ := μ)
  simp only [norm_smul] at hn
  have hA : 0 ≤ ∫ x, ‖a x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hF : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  calc
    _ ≤ (Real.sqrt (∫ x, ‖a x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hn.trans hcs) 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hF]
end CVQKD.Amplitude
end

/-! Coherent synthesis of explicitly aligned Hilbert fields. The common
exceptional set consists of square-integrable fibers; operator order is then
proved for every vector on each such fiber. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder
open CVQKD
open CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {H X Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

theorem solution [SeparableSpace H] {a : X → ℂ} {f : X → H}
    (ha : MemLp a 2 μ) (hf : MemLp f 2 μ) :
    operator (rankOneHermitian (∫ x, a x • f x ∂μ)) ≤
      (∫ x, ‖a x‖ ^ 2 ∂μ) • operator (densityIntegral (fun x => rankOneHermitian (f x)) μ) := by
  have hi := integrable_rankOne_field hf
  have hp : ∀ᵐ x ∂μ, Positive (rankOneHermitian (f x)) :=
    Eventually.of_forall (fun _ => rankOneHermitian_positive _)
  rw [densityIntegral_operator hi hp, ContinuousLinearMap.le_def]
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro u
  have hui : MemLp (fun x => inner ℂ u (f x)) 2 μ :=
    hf.const_inner u
  have hs := norm_integral_coefficient_sq_le ha hui
  have he : (∫ x, a x • inner ℂ u (f x) ∂μ) = inner ℂ u (∫ x, a x • f x ∂μ) := by
    rw [← integral_inner (𝕜 := ℂ) (integrable_coefficient_smul ha hf)]
    simp only [inner_smul_right, smul_eq_mul]
  rw [he] at hs
  have hdiag := CVQKD.Operator.complex_diagonal_rankOne_integral (ambient_integrable hi) u
  have hD : inner ℂ u (((∫ x, ‖a x‖ ^ 2 ∂μ) •
      ambientIntegral (fun x => rankOneHermitian (f x)) μ -
      operator (rankOneHermitian (∫ x, a x • f x ∂μ))) u) =
      (((∫ x, ‖a x‖ ^ 2 ∂μ) * (∫ x, ‖inner ℂ u (f x)‖ ^ 2 ∂μ) -
        ‖inner ℂ u (∫ x, a x • f x ∂μ)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ambientIntegral, rankOneHermitian_operator]
    rw [sub_apply, smul_apply, inner_sub_right,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, hdiag,
      InnerProductSpace.inner_right_rankOne_apply,
      ← inner_conj_symm (∫ x, a x • f x ∂μ) u, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hD' := congrArg (starRingEnd ℂ) hD
  rw [inner_conj_symm, Complex.conj_ofReal] at hD'
  rw [hD']
  exact ⟨rfl, sub_nonneg.mpr hs⟩
