-- Prove2me | solution 1 for Mata2024.Bridges.finiteMassFromCosineExponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:11:33.500097+00:00
-- url     : https://prove2.me/submissions/d666c0ab-55e8-4741-a433-afd611d77fb4

import Theorems.hex_aa.hex_71.Thm_Mata2024_Bridges_cosineAveragingSinc
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (ν : Measure ℝ) [SFinite ν] (hν : ν {0}=0) (B : ℝ)
    (hB : ∀ ξ : ℝ, (∫⁻ z,ENNReal.ofReal (1-Real.cos (ξ*z)) ∂ν) ≤ ENNReal.ofReal B) :
    ν univ ≤ ENNReal.ofReal B := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let A (n : ℕ) (z : ℝ) := ENNReal.ofReal (1-Real.sinc ((n:ℝ)*z))
  have hmA (n : ℕ) : Measurable (A n) := by unfold A; fun_prop
  have hI (n : ℕ) : (∫⁻ z,A n z ∂ν) ≤ ENNReal.ofReal B := by
    have H (z : ℝ) : A n z = ∫⁻ t, ENNReal.ofReal (1-Real.cos (t*((n:ℝ)*z))) ∂μ :=
      (Mata2024.Bridges.cosineAveragingSinc ((n:ℝ)*z)).symm
    rw [lintegral_congr H,lintegral_lintegral_swap (by fun_prop)]
    calc
      _ ≤ ∫⁻ _,ENNReal.ofReal B ∂μ := lintegral_mono (fun t => by
        simpa only [← mul_assoc] using hB (t*(n:ℝ)))
      _ = ENNReal.ofReal B := by
        rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc]
        simp
  have ht (z : ℝ) (hz : z≠0) : Tendsto (fun n : ℕ => Real.sinc ((n:ℝ)*z)) atTop (𝓝 0) := by
    have hz' : 0 < |z| := abs_pos.mpr hz
    have hn : Tendsto (fun n : ℕ => |(n:ℝ)*z|) atTop atTop := by
      have he (n : ℕ) : |(n:ℝ)|=(n:ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
      simp only [abs_mul,he]
      exact tendsto_natCast_atTop_atTop.atTop_mul_const hz' 
    have H := tendsto_inv_atTop_zero.comp hn
    have he : ∀ᶠ n : ℕ in atTop, ‖Real.sinc ((n:ℝ)*z)‖ ≤ |(n:ℝ)*z|⁻¹ := by
      filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hN : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
      rw [Real.norm_eq_abs,Real.sinc_of_ne_zero (mul_ne_zero hN hz),abs_div,← one_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
    exact squeeze_zero_norm' he H
  have hlim : ∀ᵐ z ∂ν, liminf (fun n => A n z) atTop=1 := by
    have hn : ∀ᵐ z ∂ν,z≠0 := measure_eq_zero_iff_ae_notMem.mp hν
    filter_upwards [hn] with z h
    have H : Tendsto (fun n => A n z) atTop (𝓝 1) := by
      simpa only [A,Function.comp_def,sub_zero,ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto (1-0)).comp (tendsto_const_nhds.sub (ht z h))
    exact H.liminf_eq
  calc
    ν univ = ∫⁻ _,(1:ℝ≥0∞) ∂ν := by simp
    _ = ∫⁻ z, liminf (fun n => A n z) atTop ∂ν := (lintegral_congr_ae hlim).symm
    _ ≤ liminf (fun n => ∫⁻ z,A n z ∂ν) atTop := lintegral_liminf_le hmA
    _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Frequently.of_forall hI)
