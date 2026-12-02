-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.derivative_power_remainder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:27:32.256587+00:00
-- url     : https://prove2.me/submissions/c238ea21-b7dd-41aa-9536-02794c7cf1de

module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (n : ℕ)
    (hdf : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ f x)
    (hd : deriv f =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ n)) :
    (fun x : ℝ ↦ f x - f 0) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ (n + 1)) := by
  have hderiv : fderiv ℝ f =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ ‖x - 0‖ ^ (n : ℝ)) := by
    rw [isBigO_iff] at hd ⊢
    obtain ⟨C, hC⟩ := hd
    refine ⟨C, ?_⟩
    filter_upwards [hC] with x hx
    simpa only [← norm_deriv_eq_norm_fderiv, sub_zero, Real.rpow_natCast,
      norm_pow, Real.norm_eq_abs, abs_pow, abs_abs] using hx
  have h := sub_isBigO_norm_rpow_add_one_of_fderiv (by positivity : (0 : ℝ) ≤ n) hdf hderiv
  rw [isBigO_iff] at h ⊢
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC] with x hx
  simpa only [sub_zero, ← Nat.cast_add_one, Real.rpow_natCast,
    norm_pow, Real.norm_eq_abs, abs_pow, abs_abs] using hx
end UnitaryProducts.PaperProof.Spin
