-- Prove2me | solution 1 for hasSum_cf_circle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:14.533022+00:00
-- url     : https://prove2.me/submissions/fd6fb771-3ef0-400d-8fa7-b8c4fe25f53b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_8b.hex_20.Thm_fourier_coe_two_pi

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ (sphere 0 1))
    (hs : Summable fun m => ‖cf (fun θ => Φ (cexp (θ * I))) m‖) (θ : ℝ) :
    HasSum (fun m : ℤ => cf (fun θ => Φ (cexp (θ * I))) m * cexp (m * θ * I))
      (Φ (cexp (θ * I))) := by
  let F : C(AddCircle (2 * π), ℂ) := ⟨fun x => Φ (AddCircle.toCircle x),
    hΦ.comp_continuous (continuous_subtype_val.comp AddCircle.continuous_toCircle)
      (fun x => (AddCircle.toCircle x).2)⟩
  have hF : ∀ x : ℝ, F x = Φ (cexp (x * I)) := by
    intro x
    simp only [F, ContinuousMap.coe_mk, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 2
    have : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp
  have hcoef : ∀ m, fourierCoeff F m = cf (fun θ => Φ (cexp (θ * I))) m := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral F m 0, zero_add, cf, real_smul]
    congr 1
    · push_cast; ring
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [smul_eq_mul, hF, fourier_coe_two_pi]
      push_cast
      ring_nf
  have hsum : Summable (fourierCoeff F) := by
    have : fourierCoeff F = fun m => cf (fun θ => Φ (cexp (θ * I))) m := funext hcoef
    rw [this]; exact hs.of_norm
  have := has_pointwise_sum_fourier_series_of_summable hsum (θ : AddCircle (2 * π))
  simpa only [hcoef, smul_eq_mul, fourier_coe_two_pi, hF] using this
