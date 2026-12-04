-- Prove2me | solution 1 for FiniteEnergyPlane.hasLoopWind_comp_ccwLoop_sub_of_injOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T22:02:38.236888+00:00
-- url     : https://prove2.me/submissions/342b3cb6-fa16-4b10-aff5-fa394d32b21e

import Mathlib
import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Theorems.hex_6d.hex_46.Thm_FiniteEnergyPlane_hasLoopWind_of_continuousOn_family
import Theorems.hex_eb.hex_71.Thm_FiniteEnergyPlane_hasLoopWind_re_mul_add_im_mul

/-! Leaf a5860178 `hasLoopWind_comp_ccwLoop_sub_of_injOn` (child of B 8b5316ef). -/

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped Real

theorem lcw_norm_ccwLoop (τ t : ℝ) (hτ : 0 ≤ τ) : ‖ccwLoop τ t‖ = τ := by
  rw [ccwLoop, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem lcw_continuous_ccwLoop (τ : ℝ) : Continuous (ccwLoop τ) := by
  unfold ccwLoop; fun_prop

theorem lcw_periodic_ccwLoop (τ : ℝ) : Function.Periodic (ccwLoop τ) 1 := by
  intro t
  simp only [ccwLoop]
  congr 1
  have : ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I
      = ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem lcw_hasLoopWind_ccwLoop (τ : ℝ) (hτ : 0 < τ) : HasLoopWind (ccwLoop τ) 1 := by
  refine ⟨lcw_continuous_ccwLoop τ, lcw_periodic_ccwLoop τ, fun t => ?_, fun t => 2 * π * t,
    by fun_prop, fun t => ?_, by simp⟩
  · rw [← norm_ne_zero_iff, lcw_norm_ccwLoop τ t hτ.le]; exact hτ.ne'
  · rw [lcw_norm_ccwLoop τ t hτ.le]; rfl

theorem lcw_hasLoopWind_const (p : ℂ) (hp : p ≠ 0) : HasLoopWind (fun _ => p) 0 := by
  refine ⟨continuous_const, fun _ => rfl, fun _ => hp, fun _ => Complex.arg p, continuous_const,
    fun _ => (Complex.norm_mul_exp_arg_mul_I p).symm, by simp⟩

theorem lcw_det_eq (A : ℂ →L[ℝ] ℂ) :
    LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) = (starRingEnd ℂ (A 1) * A Complex.I).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]
  ring

theorem lcw_apply_eq (A : ℂ →L[ℝ] ℂ) (z : ℂ) :
    A z = (z.re : ℂ) * A 1 + (z.im : ℂ) * A Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simp [Complex.real_smul, Complex.re_add_im]
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

theorem lcw_hasLoopWind_comp_ccwLoop_sub_of_injOn_aux (φ : ℂ → ℂ) (r : ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφi : Set.InjOn φ (ball 0 r))
    (hφd : 0 < LinearMap.det (fderiv ℝ φ 0 : ℂ →ₗ[ℝ] ℂ)) (τ : ℝ) (hτ : 0 < τ) (hτr : τ < r) :
    HasLoopWind (fun t => φ (ccwLoop τ t) - φ 0) 1 := by
  set A := fderiv ℝ φ 0 with hA
  have hd : HasFDerivAt φ A 0 := ((hφ.differentiable (by simp)) 0).hasFDerivAt
  have hc : ∀ t, ‖ccwLoop τ t‖ = τ := fun t => lcw_norm_ccwLoop τ t hτ.le
  have hpq : 0 < (starRingEnd ℂ (A 1) * A Complex.I).im := by rw [← lcw_det_eq]; exact hφd
  have hp0 : A 1 ≠ 0 := by intro h; rw [h] at hpq; simp at hpq
  have hAinj : Function.Injective (A : ℂ →ₗ[ℝ] ℂ) :=
    (LinearMap.equivOfDetNeZero _ hφd.ne').injective
  have hcne : ∀ t, ccwLoop τ t ≠ 0 := fun t h => by
    have := hc t; rw [h, norm_zero] at this; exact hτ.ne this
  let F : ℝ → ℝ → ℂ := fun l t =>
    if l = 0 then A (ccwLoop τ t) else (φ ((l : ℂ) * ccwLoop τ t) - φ 0) / (l : ℂ)
  have hcont : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨l0, t0⟩
    by_cases hl0 : l0 = 0
    · subst hl0
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp
        ((A.continuous.comp (lcw_continuous_ccwLoop τ)).continuousAt (x := t0)) (ε / 2)
        (by positivity)
      have ho := hd.isLittleO.def (c := ε / (4 * τ)) (by positivity)
      obtain ⟨δ2, hδ2, h2⟩ := Metric.eventually_nhds_iff.mp ho
      refine ⟨min δ1 (δ2 / τ), by positivity, ?_⟩
      rintro ⟨l, t⟩ hlt
      simp only [Prod.dist_eq, max_lt_iff, lt_min_iff] at hlt
      obtain ⟨⟨hl1, ht1⟩, hl2, ht2⟩ := hlt
      have b2 : ‖A (ccwLoop τ t) - A (ccwLoop τ t0)‖ < ε / 2 := by
        have := h1 ht1; rwa [dist_eq_norm] at this
      show dist (F l t) (F 0 t0) < ε
      have hF0 : F 0 t0 = A (ccwLoop τ t0) := by simp [F]
      rw [hF0, dist_eq_norm]
      by_cases hl : l = 0
      · have : F l t = A (ccwLoop τ t) := by simp [F, hl]
        rw [this]; linarith
      · have hFl : F l t = (φ ((l : ℂ) * ccwLoop τ t) - φ 0) / (l : ℂ) := by simp [F, hl]
        rw [hFl]
        have hy : dist ((l : ℂ) * ccwLoop τ t) 0 < δ2 := by
          rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, hc]
          rw [Real.dist_eq, sub_zero] at hl2
          rwa [lt_div_iff₀ hτ] at hl2
        have key := h2 hy
        simp only [sub_zero] at key
        have hAl : A ((l : ℂ) * ccwLoop τ t) = (l : ℂ) * A (ccwLoop τ t) := by
          rw [← Complex.real_smul, map_smul, Complex.real_smul]
        have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl
        have e1 : (φ ((l : ℂ) * ccwLoop τ t) - φ 0) / l - A (ccwLoop τ t)
            = (φ ((l : ℂ) * ccwLoop τ t) - φ 0 - A ((l : ℂ) * ccwLoop τ t)) / l := by
          rw [hAl]; field_simp
        have b1 : ‖(φ ((l : ℂ) * ccwLoop τ t) - φ 0) / l - A (ccwLoop τ t)‖ ≤ ε / 4 := by
          rw [e1, norm_div, Complex.norm_real, Real.norm_eq_abs]
          have hl' : 0 < |l| := abs_pos.mpr hl
          rw [div_le_iff₀ hl']
          calc _ ≤ ε / (4 * τ) * ‖(l : ℂ) * ccwLoop τ t‖ := key
            _ = ε / 4 * |l| := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hc]; field_simp
        calc ‖(φ ((l : ℂ) * ccwLoop τ t) - φ 0) / l - A (ccwLoop τ t0)‖
            = ‖((φ ((l : ℂ) * ccwLoop τ t) - φ 0) / l - A (ccwLoop τ t))
                + (A (ccwLoop τ t) - A (ccwLoop τ t0))‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
          _ < ε := by linarith
    · have hG : ContinuousAt
          (fun p : ℝ × ℝ => (φ ((p.1 : ℂ) * ccwLoop τ p.2) - φ 0) / (p.1 : ℂ)) (l0, t0) := by
        apply ContinuousAt.div
        · exact ((hφ.continuous.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
            ((lcw_continuous_ccwLoop τ).comp continuous_snd))).sub continuous_const).continuousAt
        · exact (Complex.continuous_ofReal.comp continuous_fst).continuousAt
        · exact_mod_cast hl0
      apply hG.congr
      have : ∀ᶠ p : ℝ × ℝ in 𝓝 (l0, t0), p.1 ≠ 0 :=
        continuous_fst.continuousAt.eventually_ne hl0
      filter_upwards [this] with p hp
      simp [F, hp]
  have hper : ∀ l ∈ Set.Icc (0 : ℝ) 1, Function.Periodic (F l) 1 := by
    intro l _ t
    simp only [F, lcw_periodic_ccwLoop τ t]
  have hne : ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ t, F l t ≠ 0 := by
    intro l hl t
    by_cases h0 : l = 0
    · simp only [F, h0, if_true]
      intro h
      exact hcne t (hAinj (by simpa using h))
    · simp only [F, h0, if_false]
      have hlpos : 0 < l := lt_of_le_of_ne hl.1 (Ne.symm h0)
      have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast h0
      refine div_ne_zero (sub_ne_zero.mpr fun h => ?_) hlC
      have hmem : (l : ℂ) * ccwLoop τ t ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlpos, hc]
        nlinarith [hl.2]
      have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self (hτ.trans hτr)
      have := hφi hmem h0mem h
      exact mul_ne_zero hlC (hcne t) this
  have hk0 : HasLoopWind (F 0) 1 := by
    have hF0 : F 0 = fun t => ((ccwLoop τ t).re : ℂ) * A 1 + ((ccwLoop τ t).im : ℂ) * A Complex.I := by
      funext t; simp only [F, if_true]; exact lcw_apply_eq A _
    rw [hF0]
    simpa using hasLoopWind_re_mul_add_im_mul (lcw_hasLoopWind_ccwLoop τ hτ)
      (lcw_hasLoopWind_const _ hp0) continuous_const (fun _ => rfl) (fun _ => hpq)
  have hfam := hasLoopWind_of_continuousOn_family (a := 0) (b := 1) F hcont.continuousOn hper hne
    hk0 1 ⟨zero_le_one, le_rfl⟩
  have hF1 : F 1 = fun t => φ (ccwLoop τ t) - φ 0 := by funext t; simp [F]
  rwa [hF1] at hfam

end FiniteEnergyPlane

theorem solution (φ : ℂ → ℂ) (r : ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφi : Set.InjOn φ (Metric.ball 0 r))
    (hφd : 0 < LinearMap.det (fderiv ℝ φ 0 : ℂ →ₗ[ℝ] ℂ)) (τ : ℝ) (hτ : 0 < τ) (hτr : τ < r) :
    FiniteEnergyPlane.HasLoopWind (fun t => φ (FiniteEnergyPlane.ccwLoop τ t) - φ 0) 1 :=
  FiniteEnergyPlane.lcw_hasLoopWind_comp_ccwLoop_sub_of_injOn_aux φ r hφ hφi hφd τ hτ hτr

