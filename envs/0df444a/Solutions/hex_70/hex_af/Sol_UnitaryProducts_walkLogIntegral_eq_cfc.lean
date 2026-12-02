-- Prove2me | solution 1 for UnitaryProducts.walkLogIntegral_eq_cfc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:32.642565+00:00
-- url     : https://prove2.me/submissions/1f0bb3c2-fc35-4456-919d-8c03786494e9

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Theorems.hex_48.hex_c7.Thm_UnitaryProducts_cfc_unit_chord
public import Theorems.hex_9c.hex_b7.Thm_UnitaryProducts_Prose_integral_log_chord
public import Theorems.hex_f5.hex_3c.Thm_UnitaryProducts_Prose_chord_cut_contradiction
public import Theorems.hex_03.hex_7f.Thm_UnitaryProducts_chord_ne_zero_of_slitPlane
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
open MeasureTheory Prose
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts
theorem _root_.solution (V : 𝕄) [IsStarNormal V]
    (hspec : spectrum ℂ V ⊆ Complex.slitPlane) :
    walkLogIntegral V = cfc Complex.log V := by
  let f : ℝ → ℂ → ℂ := fun t z ↦ (z - 1) * (1 + t • (z - 1))⁻¹
  have hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ spectrum ℂ V) := by
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.inv₀ (by fun_prop)
    intro p hp he
    have hi : (1 + p.1 • (p.2 - 1)).im = 0 := by rw [he]; rfl
    have hpos := (chord_cut_contradiction (hspec hp.2) hp.1 hi).2
    simp only [he, Complex.zero_re, lt_self_iff_false] at hpos
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (spectrum.isCompact V)).exists_bound_of_continuousOn hf
  have hcfc := cfc_setIntegral (μ := volume) measurableSet_Icc f (fun _ ↦ C) V hf
    (ae_restrict_of_forall_mem measurableSet_Icc (fun t ht z hz ↦ hC (t, z) ⟨ht, hz⟩))
    (integrableOn_const (C := C) isCompact_Icc.measure_lt_top.ne (by finiteness)).hasFiniteIntegral
  have hscalar : ∀ z ∈ spectrum ℂ V, ∫ t in Icc (0 : ℝ) 1, f t z = Complex.log z := by
    intro z hz
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    change (∫ t : ℝ in (0 : ℝ)..1, (z - 1) * (1 + t • (z - 1))⁻¹) = Complex.log z
    simpa only [div_eq_mul_inv, Complex.real_smul] using integral_log_chord (hspec hz)
  have hpoint : ∀ t ∈ Icc (0 : ℝ) 1,
      cfc (f t) V = (V - 1) * walkLogResolvent V t := by
    intro t ht
    have hne : ∀ z ∈ spectrum ℂ V, 1 + t • (z - 1) ≠ 0 := fun z hz ↦
      chord_ne_zero_of_slitPlane (hspec hz) ht
    change cfc (fun z : ℂ ↦ (z - 1) * (1 + t • (z - 1))⁻¹) V = _
    have hinv : ContinuousOn (fun z : ℂ ↦ (1 + t • (z - 1))⁻¹) (spectrum ℂ V) :=
      (by fun_prop : ContinuousOn (fun z : ℂ ↦ 1 + t • (z - 1)) (spectrum ℂ V)).inv₀ hne
    rw [cfc_mul (fun z : ℂ ↦ z - 1) (fun z : ℂ ↦ (1 + t • (z - 1))⁻¹)
      V (by fun_prop) hinv,
      cfc_sub (fun z : ℂ ↦ z) (fun _ ↦ 1) V,
      cfc_id' ℂ V, cfc_const (p := IsStarNormal) 1 V,
      cfc_inv (p := IsStarNormal) (fun z : ℂ ↦ 1 + t • (z - 1)) V hne (by fun_prop) inferInstance,
      cfc_unit_chord]
    simp only [map_one, walkLogResolvent]
  rw [cfc_congr hscalar] at hcfc
  rw [walkLogIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc, hcfc]
  exact integral_congr_ae
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ (hpoint t ht).symm)
end UnitaryProducts
