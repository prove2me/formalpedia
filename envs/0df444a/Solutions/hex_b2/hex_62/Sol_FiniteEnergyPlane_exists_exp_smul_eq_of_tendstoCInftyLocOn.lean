-- Prove2me | solution 1 for FiniteEnergyPlane.exists_exp_smul_eq_of_tendstoCInftyLocOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-08T06:32:47.556175+00:00
-- url     : https://prove2.me/submissions/025dbc02-ab8e-488b-b7ff-bae2f302ebff

import Definitions.hex_62.hex_74.Def_FiniteEnergyPlane_OpenBook
import Theorems.hex_27.hex_54.Thm_FiniteEnergyPlane_exists_equiv_hasStrictFDerivAt_exp_smul_sub
import Theorems.hex_50.hex_b0.Thm_FiniteEnergyPlane_exists_tendsto_zero_of_tendsto_fderiv
import Theorems.hex_ed.hex_03.Thm_FiniteEnergyPlane_norm_sub_lt_of_tendstoCInftyLocOn
import Theorems.hex_56.hex_b8.Thm_FiniteEnergyPlane_norm_fderiv_sub_le_of_tendstoCInftyLocOn

open Metric Filter Topology FiniteEnergyPlane

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (u₀ : ℂ → V 1) (hu₀ : ContDiff ℝ 1 u₀) (y : ℝ → V 1)
    (hy : IsReebTrajectory H y) (t₀ : ℝ) (h0 : u₀ 0 = y t₀)
    (htr : ∀ v : ℂ, v ≠ 0 → ∀ c : ℝ,
      fderiv ℝ (fun z => proj H (u₀ z)) 0 v ≠ c • reeb H (proj H (u₀ 0)))
    (v : ℕ → ℂ → V 1) (hv : ∀ k, ContDiff ℝ 1 (v k))
    (hlim : JHolomorphic.TendstoCInftyLocOn v u₀ Set.univ) :
    ∃ (s : ℕ → ℝ) (z : ℕ → ℂ) (t : ℕ → ℝ), Tendsto s atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 0) ∧
      Tendsto t atTop (𝓝 t₀) ∧ ∀ᶠ k in atTop, Real.exp (2 * s k) • v k (z k) = y (t k) := by
  -- `Φ(s, z, t) = e^{2s} u₀(z) - y(t)` is a local diffeomorphism at `p = (0, 0, t₀)`
  obtain ⟨L, -, hL⟩ := exists_equiv_hasStrictFDerivAt_exp_smul_sub H hH u₀ hu₀ y hy t₀ h0 htr
  set p : ℝ × ℂ × ℝ := ((0 : ℝ), (0 : ℂ), t₀) with hpdef
  have hp : Real.exp (2 * p.1) • u₀ p.2.1 - y p.2.2 = 0 := by simp [hpdef, h0]
  -- the perturbation `hₖ(s, z, t) = e^{2s} (vₖ(z) - u₀(z))` and its derivative
  set Z : ℝ × ℂ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ)) with hZdef
  set Sd : ℝ × ℂ × ℝ →L[ℝ] ℝ := 2 • ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ) with hSdef
  have hE : ∀ q : ℝ × ℂ × ℝ, HasFDerivAt (fun q : ℝ × ℂ × ℝ => Real.exp (2 * q.1))
      (Real.exp (2 * q.1) • Sd) q := by
    intro q
    have h1 : HasFDerivAt (fun q : ℝ × ℂ × ℝ => 2 * q.1) Sd q := by
      convert Sd.hasFDerivAt (x := q) using 1
      funext q; simp [hSdef]
    exact (Real.hasDerivAt_exp (2 * q.1)).comp_hasFDerivAt q h1
  have hw : ∀ k, ContDiff ℝ 1 (fun z => v k z - u₀ z) := fun k => (hv k).sub hu₀
  have hD : ∀ k (q : ℝ × ℂ × ℝ), HasFDerivAt
      (fun q : ℝ × ℂ × ℝ => Real.exp (2 * q.1) • (v k q.2.1 - u₀ q.2.1))
      (Real.exp (2 * q.1) • ((fderiv ℝ (fun z => v k z - u₀ z) q.2.1).comp Z) +
        (Real.exp (2 * q.1) • Sd).smulRight (v k q.2.1 - u₀ q.2.1)) q := by
    intro k q
    have hz : HasFDerivAt (fun q : ℝ × ℂ × ℝ => v k q.2.1 - u₀ q.2.1)
        ((fderiv ℝ (fun z => v k z - u₀ z) q.2.1).comp Z) q :=
      HasFDerivAt.comp q (f := fun q : ℝ × ℂ × ℝ => q.2.1) (g := fun z => v k z - u₀ z)
        ((hw k).differentiable (by norm_num) q.2.1).hasFDerivAt Z.hasFDerivAt
    exact (hE q).smul hz
  -- `hₖ(p) → 0`
  have hp0 : Tendsto (fun k => Real.exp (2 * p.1) • (v k p.2.1 - u₀ p.2.1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [norm_sub_lt_of_tendstoCInftyLocOn hlim (Set.subset_univ _)
      isCompact_singleton hε] with k hk
    simpa [hpdef, dist_eq_norm] using hk 0 rfl
  -- `Dhₖ → 0` uniformly on `B(p, 1)`
  have hpD : TendstoUniformlyOn (fun k q => fderiv ℝ
      (fun q : ℝ × ℂ × ℝ => Real.exp (2 * q.1) • (v k q.2.1 - u₀ q.2.1)) q) 0 atTop
      (ball p 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set C : ℝ := 3 * Real.exp 2 with hC
    have hCpos : 0 < C := by positivity
    have hK : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
    have hε' : 0 < ε / (2 * C) := by positivity
    filter_upwards [norm_sub_lt_of_tendstoCInftyLocOn hlim (Set.subset_univ _) hK hε',
      norm_fderiv_sub_le_of_tendstoCInftyLocOn hlim (Set.subset_univ _) hK hε'] with k h0k h1k
    intro q hq
    rw [Pi.zero_apply, dist_zero_left, (hD k q).fderiv]
    have hq' : ‖q - p‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hq
    have hs : |q.1| < 1 := by
      have := (norm_fst_le (q - p)).trans_lt hq'
      simpa [hpdef] using this
    have hz : q.2.1 ∈ closedBall (0 : ℂ) 1 := by
      have := ((norm_fst_le _).trans (norm_snd_le (q - p))).trans_lt hq'
      rw [mem_closedBall, dist_zero_right]
      simpa [hpdef] using this.le
    have hexp : Real.exp (2 * q.1) ≤ Real.exp 2 := by
      apply Real.exp_le_exp.2
      have := (abs_lt.1 hs).2; linarith
    have hw0 := h0k q.2.1 hz
    have hw1 : ‖fderiv ℝ (fun z => v k z - u₀ z) q.2.1‖ ≤ ε / (2 * C) := by
      have he : fderiv ℝ (fun z => v k z - u₀ z) q.2.1 =
          fderiv ℝ (v k) q.2.1 - fderiv ℝ u₀ q.2.1 :=
        (((hv k).differentiable (by norm_num) _).hasFDerivAt.sub
          (hu₀.differentiable (by norm_num) _).hasFDerivAt).fderiv
      rw [he]
      exact h1k q.2.1 hz
    have hS : ‖Sd‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q => ?_
      have : Sd q = 2 * q.1 := by simp [hSdef]
      rw [this, norm_mul, Real.norm_two]
      gcongr
      exact norm_fst_le q
    have hZ : ‖Z‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q => ?_
      have : Z q = q.2.1 := by simp [hZdef]
      rw [this, one_mul]
      exact (norm_fst_le q.2).trans (norm_snd_le q)
    have he0 : 0 ≤ Real.exp (2 * q.1) := (Real.exp_pos _).le
    calc ‖Real.exp (2 * q.1) • ((fderiv ℝ (fun z => v k z - u₀ z) q.2.1).comp Z) +
          (Real.exp (2 * q.1) • Sd).smulRight (v k q.2.1 - u₀ q.2.1)‖
        ≤ ‖Real.exp (2 * q.1) • ((fderiv ℝ (fun z => v k z - u₀ z) q.2.1).comp Z)‖ +
          ‖(Real.exp (2 * q.1) • Sd).smulRight (v k q.2.1 - u₀ q.2.1)‖ := norm_add_le _ _
      _ ≤ Real.exp 2 * (ε / (2 * C) * 1) + (Real.exp 2 * 2) * (ε / (2 * C)) := by
          gcongr
          · rw [norm_smul, Real.norm_of_nonneg he0]
            gcongr
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            gcongr
          · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg he0]
            gcongr
      _ = ε / 2 := by rw [hC]; field_simp; norm_num
      _ < ε := half_lt_self hε
  -- zeros of `Φ + hₖ` near `p` are the required points
  obtain ⟨-, -, -, x, hx, hx0⟩ := exists_tendsto_zero_of_tendsto_fderiv hL hp one_pos
    (fun k q _ => (hD k q).differentiableAt) hp0 hpD
  refine ⟨fun k => (x k).1, fun k => (x k).2.1, fun k => (x k).2.2, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_fst.tendsto _).comp hx :)
  · exact (((continuous_fst.comp continuous_snd).tendsto _).comp hx :)
  · exact (((continuous_snd.comp continuous_snd).tendsto _).comp hx :)
  · filter_upwards [hx0] with k hk
    have : Real.exp (2 * (x k).1) • u₀ (x k).2.1 - y (x k).2.2 +
        Real.exp (2 * (x k).1) • (v k (x k).2.1 - u₀ (x k).2.1) = 0 := hk
    rw [smul_sub] at this
    exact sub_eq_zero.1 (by rw [← this]; abel)
