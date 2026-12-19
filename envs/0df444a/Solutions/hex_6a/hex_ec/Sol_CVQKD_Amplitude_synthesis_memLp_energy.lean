-- Prove2me | solution 1 for CVQKD.Amplitude.synthesis_memLp_energy
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:10.180177+00:00
-- url     : https://prove2.me/submissions/7e35aa68-4b6c-4813-9ce9-52464a38fb02

import Definitions.hex_ef.hex_b6.Def_CVQKD_Amplitude_Fields
import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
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
omit [CompleteSpace H]

theorem solution [SFinite μ] [SFinite ν]
    {a : X → ℂ} {f : X × Y → H} (ha : MemLp a 2 μ) (hf : MemLp f 2 (μ.prod ν)) :
    MemLp (synthesis a f μ) 2 ν ∧
      (∫ y, ‖synthesis a f μ y‖ ^ 2 ∂ν) ≤
        (∫ x, ‖a x‖ ^ 2 ∂μ) * (∫ z, ‖f z‖ ^ 2 ∂μ.prod ν) := by
  have hm : AEStronglyMeasurable (synthesis a f μ) ν :=
    (ha.1.comp_fst.smul hf.1).prod_swap.integral_prod_right'
  have hi := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  have hb : ∀ᵐ y ∂ν, ‖synthesis a f μ y‖ ^ 2 ≤
      (∫ x, ‖a x‖ ^ 2 ∂μ) * (∫ x, ‖f (x,y)‖ ^ 2 ∂μ) := by
    filter_upwards [memLp_fiber_right hf] with y hy
    exact norm_integral_coefficient_sq_le ha hy
  have hboundi := hi.integral_prod_right.const_mul (∫ x, ‖a x‖ ^ 2 ∂μ)
  have hsi := hboundi.mono_nonneg (hm.norm.pow 2)
    (Eventually.of_forall (fun _ => sq_nonneg _)) hb
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hsi, ?_⟩
  calc
    _ ≤ ∫ y, (∫ x, ‖a x‖ ^ 2 ∂μ) * (∫ x, ‖f (x,y)‖ ^ 2 ∂μ) ∂ν :=
      integral_mono_ae hsi hboundi hb
    _ = _ := by rw [integral_const_mul, ← integral_prod_symm _ hi]
