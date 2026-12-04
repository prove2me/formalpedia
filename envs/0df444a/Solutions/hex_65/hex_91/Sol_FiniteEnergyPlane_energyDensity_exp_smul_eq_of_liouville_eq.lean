-- Prove2me | solution 1 for FiniteEnergyPlane.energyDensity_exp_smul_eq_of_liouville_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T22:23:23.896893+00:00
-- url     : https://prove2.me/submissions/d9884ca6-6116-4376-847a-68fa12eb90eb

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib
import Theorems.hex_57.hex_60.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface

open Set Metric Filter Topology
open FiniteEnergyPlane

set_option autoImplicit false

namespace LFE_D

theorem main {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (w : ℂ → V n) (R K : ℝ)
    (hS : Set.MapsTo w (ball 0 R) (energySurface H))
    (hls : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (ds w z) = -(K * z.im))
    (hlt : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (dt w z) = K * z.re)
    (φ : ℝ → ℝ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
    energyDensity H φ (fun z => Real.exp (K * (‖z‖ ^ 2 - 1)) • w z) z =
      deriv φ (K * (‖z‖ ^ 2 - 1) / 2) * (K ^ 2 * ‖z‖ ^ 2) +
        φ (K * (‖z‖ ^ 2 - 1) / 2) * omega0 (ds w z) (dt w z) := by
  -- pointwise identification of `proj` and `aCoord`
  have hpt : ∀ ζ ∈ ball (0 : ℂ) R,
      proj H (Real.exp (K * (‖ζ‖ ^ 2 - 1)) • w ζ) = w ζ ∧
        aCoord H (Real.exp (K * (‖ζ‖ ^ 2 - 1)) • w ζ) = K * (‖ζ‖ ^ 2 - 1) / 2 := by
    intro ζ hζ
    set c := K * (‖ζ‖ ^ 2 - 1)
    have hxS : w ζ ∈ energySurface H := hS hζ
    have hproj := proj_smul_eq_of_mem_energySurface H hH (w ζ) hxS (Real.exp c) (Real.exp_pos c)
    refine ⟨hproj, ?_⟩
    have hx0 : w ζ ≠ 0 := by
      rintro h0
      have := hH.2.2 (w ζ) hxS
      rw [h0] at this; simp at this
    have hrE : scaleToS H (Real.exp c • w ζ) * Real.exp c = 1 := by
      have h := hproj
      rw [proj, smul_smul] at h
      have h2 : (scaleToS H (Real.exp c • w ζ) * Real.exp c - 1) • w ζ = 0 := by
        rw [sub_smul, h, one_smul, sub_self]
      have := (smul_eq_zero.mp h2).resolve_right hx0
      linarith
    have hr : scaleToS H (Real.exp c • w ζ) = Real.exp (-c) := by
      rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_left hrE
    rw [aCoord, hr, Real.log_exp]; ring
  have hnhds : ball (0 : ℂ) R ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hwev : (fun ζ => proj H (Real.exp (K * (‖ζ‖ ^ 2 - 1)) • w ζ)) =ᶠ[𝓝 z] w :=
    Filter.eventually_of_mem hnhds fun ζ hζ => (hpt ζ hζ).1
  have haev : (fun ζ => aCoord H (Real.exp (K * (‖ζ‖ ^ 2 - 1)) • w ζ)) =ᶠ[𝓝 z]
      fun ζ => K * (‖ζ‖ ^ 2 - 1) / 2 :=
    Filter.eventually_of_mem hnhds fun ζ hζ => (hpt ζ hζ).2
  -- derivative of the explicit `a`
  have hda : HasFDerivAt (fun ζ : ℂ => K * (‖ζ‖ ^ 2 - 1) / 2)
      ((K / 2) • (2 • innerSL ℝ z)) z := by
    have h1 := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have h2 : HasFDerivAt (fun ζ : ℂ => (K / 2) * (‖ζ‖ ^ 2 - 1)) ((K / 2) • (2 • innerSL ℝ z)) z :=
      (h1.sub_const 1).const_mul (K / 2)
    convert h2 using 1
    funext ζ; ring
  have hds_a : ds (fun ζ => aCoord H (Real.exp (K * (‖ζ‖ ^ 2 - 1)) • w ζ)) z = K * z.re := by
    rw [ds, haev.fderiv_eq, hda.fderiv]
    simp [Complex.inner, smul_eq_mul]; ring
  have hdt_a : dt (fun ζ => aCoord H (Real.exp (K * (‖ζ‖ ^ 2 - 1)) • w ζ)) z = K * z.im := by
    rw [dt, haev.fderiv_eq, hda.fderiv]
    simp [Complex.inner, smul_eq_mul]; ring
  have hds_w : ds (fun ζ => proj H (Real.exp (K * (‖ζ‖ ^ 2 - 1)) • w ζ)) z = ds w z := by
    rw [ds, ds, hwev.fderiv_eq]
  have hdt_w : dt (fun ζ => proj H (Real.exp (K * (‖ζ‖ ^ 2 - 1)) • w ζ)) z = dt w z := by
    rw [dt, dt, hwev.fderiv_eq]
  simp only [energyDensity]
  rw [hds_a, hdt_a, hds_w, hdt_w, (hpt z hz).1, (hpt z hz).2, hls z hz, hlt z hz]
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hn]; ring

end LFE_D

open FiniteEnergyPlane

open Metric

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (w : ℂ → V n) (R K : ℝ)
    (hS : Set.MapsTo w (ball 0 R) (energySurface H))
    (hls : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (ds w z) = -(K * z.im))
    (hlt : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (dt w z) = K * z.re)
    (φ : ℝ → ℝ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
    energyDensity H φ (fun z => Real.exp (K * (‖z‖ ^ 2 - 1)) • w z) z =
      deriv φ (K * (‖z‖ ^ 2 - 1) / 2) * (K ^ 2 * ‖z‖ ^ 2) +
        φ (K * (‖z‖ ^ 2 - 1) / 2) * omega0 (ds w z) (dt w z) :=
  LFE_D.main H hH w R K hS hls hlt φ z hz
