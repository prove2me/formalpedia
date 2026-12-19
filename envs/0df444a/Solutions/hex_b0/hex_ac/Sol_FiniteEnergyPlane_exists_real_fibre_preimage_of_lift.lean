-- Prove2me | solution 1 for FiniteEnergyPlane.exists_real_fibre_preimage_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T15:13:38.536198+00:00
-- url     : https://prove2.me/submissions/8ff327d5-78f7-4127-9242-be30e326dd76

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib
import Theorems.hex_79.hex_85.Thm_FiniteEnergyPlane_exists_contDiff_hasCompactSupport_leftInverse_of_injOn



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem sec_ccwLoop_add_one (t : ℝ) : ccwLoop 1 (t + 1) = ccwLoop 1 t := by
  have h : ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by push_cast; ring
  simp only [ccwLoop]
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem sec_hasDerivAt_ccwLoop (t : ℝ) :
    HasDerivAt (ccwLoop 1) (2 * π * Complex.I * ccwLoop 1 t) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((2 * π * t : ℝ) : ℂ) * Complex.I) (2 * π * Complex.I) t := by
    have h := ((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp.mul_const Complex.I
    simpa using h
  have h2 := h1.cexp.const_mul ((1 : ℝ) : ℂ)
  refine h2.congr_deriv ?_
  simp only [ccwLoop]; ring

theorem sec_contDiff_ccwLoop : ContDiff ℝ ∞ (ccwLoop 1) := by
  unfold ccwLoop
  exact contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp)

/-- BDRY: real fibres cover a uniform neighbourhood of the boundary loop in the parameter disk. -/
theorem exists_real_fibre_preimage_of_lift_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : ℂ → E) (ρ : ℝ) (he : ContDiff ℝ ∞ e)
    (hinj : InjOn e (ball 0 ρ)) (himm : ∀ z ∈ ball (0 : ℂ) ρ, Function.Injective (fderiv ℝ e z))
    (c : ℝ) (hc : 0 < c) (Φ : ℂ × ℂ → E)
    (hΦ : ∀ t b : ℝ, |b| < c → ContDiffAt ℝ ∞ Φ (ccwLoop 1 t, (b : ℂ)) ∧
      Function.Injective (fderiv ℝ Φ (ccwLoop 1 t, (b : ℂ))))
    (g : ℝ × ℝ → ℂ) (hg : Continuous g)
    (hgΦ : ∀ t b : ℝ, |b| < c → g (t, b) ∈ ball (0 : ℂ) ρ ∧
      Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) (s : ℝ) (hs : 0 < s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, ∀ y : ℂ, dist y (g (t, 0)) < κ →
      ∃ t' b : ℝ, |t' - t| < s ∧ |b| < s ∧ |b| < c ∧ g (t', b) = y := by
  have hper : ∀ t b : ℝ, |b| < c → g (t + 1, b) = g (t, b) := fun t b hb => by
    refine hinj (hgΦ _ _ hb).1 (hgΦ _ _ hb).1 ?_
    rw [← (hgΦ _ _ hb).2, ← (hgΦ _ _ hb).2, sec_ccwLoop_add_one]
  have hc0 : |(0 : ℝ)| < c := by simpa using hc
  -- local openness
  have hopen : ∀ t : ℝ, map g (𝓝 (t, 0)) = 𝓝 (g (t, 0)) := by
    intro t
    have hg0 := (hgΦ t 0 hc0).1
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 isOpen_ball _ hg0
    have hKρ : closedBall (g (t, 0)) (r / 2) ⊆ ball (0 : ℂ) ρ :=
      (closedBall_subset_ball (by linarith)).trans hrb
    obtain ⟨q, hq, -, hqe⟩ := exists_contDiff_hasCompactSupport_leftInverse_of_injOn e he _
      (isCompact_closedBall (g (t, 0)) (r / 2)) (hinj.mono hKρ) fun z hz => himm z (hKρ hz)
    set X : ℝ × ℝ → ℂ × ℂ := fun p => (ccwLoop 1 p.1, (p.2 : ℂ)) with hX
    have hXs : ContDiff ℝ ∞ X := (sec_contDiff_ccwLoop.comp contDiff_fst).prodMk
      (Complex.ofRealCLM.contDiff.comp contDiff_snd)
    have hnb : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), |p.2| < c ∧ g p ∈ closedBall (g (t, 0)) (r / 2) := by
      refine (continuous_snd.abs.continuousAt.eventually_lt continuousAt_const (by simpa using hc)).and
        (hg.continuousAt.eventually_mem (closedBall_mem_nhds _ (by linarith)))
    have hev : g =ᶠ[𝓝 (t, 0)] fun p => q (Φ (X p)) := by
      filter_upwards [hnb] with p hp
      have h1 := (hgΦ p.1 p.2 hp.1).2
      show g p = q (Φ (ccwLoop 1 p.1, (p.2 : ℂ)))
      rw [h1, hqe _ hp.2]
    have hΦ0 := hΦ t 0 hc0
    have hX0 : X (t, 0) = (ccwLoop 1 t, ((0 : ℝ) : ℂ)) := rfl
    have hgs : ContDiffAt ℝ ∞ g (t, 0) := by
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact hq.contDiffAt.comp (t, (0 : ℝ))
        (ContDiffAt.comp (t, (0 : ℝ)) (g := Φ) (f := X) (by rw [hX0]; exact hΦ0.1) hXs.contDiffAt)
    have hstr : HasStrictFDerivAt g (fderiv ℝ g (t, 0)) (t, 0) :=
      hgs.hasStrictFDerivAt (by simp)
    -- derivative of X
    have hXd : HasFDerivAt X (((2 * π * Complex.I * ccwLoop 1 t) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))).prod
          (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) (t, 0) := by
      refine HasFDerivAt.prodMk ?_ (Complex.ofRealCLM.hasFDerivAt.comp _ hasFDerivAt_snd)
      have h := (sec_hasDerivAt_ccwLoop t).hasFDerivAt.comp (t, (0 : ℝ))
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ))))
      refine h.congr_fderiv ?_
      ext <;> simp
    have hcomp : (fderiv ℝ e (g (t, 0))).comp (fderiv ℝ g (t, 0)) =
        (fderiv ℝ Φ (X (t, 0))).comp (fderiv ℝ X (t, 0)) := by
      have h1 : (fun p => e (g p)) =ᶠ[𝓝 (t, 0)] fun p => Φ (X p) := by
        filter_upwards [hnb] with p hp using ((hgΦ p.1 p.2 hp.1).2).symm
      rw [← fderiv_comp (t, (0 : ℝ)) (he.differentiable (by simp) _)
        (hgs.differentiableAt (by simp)),
        ← fderiv_comp (t, (0 : ℝ)) (g := Φ) (by rw [hX0]; exact hΦ0.1.differentiableAt (by simp))
          (hXs.differentiable (by simp) _)]
      exact h1.fderiv_eq
    have hinjg : Function.Injective (fderiv ℝ g (t, 0)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 := DFunLike.congr_fun hcomp v
      simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h1
      have h2 := hΦ0.2 (a₁ := fderiv ℝ X (t, 0) v) (a₂ := 0) (by rw [map_zero]; exact h1.symm)
      rw [hXd.fderiv] at h2
      have h3 := congrArg Prod.fst h2
      have h4 := congrArg Prod.snd h2
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Complex.ofRealCLM_apply, Prod.fst_zero, Prod.snd_zero, smul_eq_mul, mul_eq_zero,
        Complex.ofReal_eq_zero] at h3 h4
      have hne : ccwLoop 1 t ≠ 0 := by simp [ccwLoop, Complex.exp_ne_zero]
      have h5 : v.1 = 0 := by
        rcases h3 with h3 | h3
        · exfalso
          rcases h3 with h3 | h3
          · rcases h3 with h3 | h3
            · rcases h3 with h3 | h3
              · norm_num at h3
              · exact Real.pi_ne_zero h3
            · exact Complex.I_ne_zero h3
          · exact hne h3
        · exact h3
      exact Prod.ext h5 h4
    have hsurj : LinearMap.range (fderiv ℝ g (t, 0) : ℝ × ℝ →ₗ[ℝ] ℂ) = ⊤ := by
      refine LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ g (t, 0) : ℝ × ℝ →ₗ[ℝ] ℂ)) ?_).1 hinjg)
      simp [Complex.finrank_real_complex]
    exact hstr.map_nhds_eq_of_surj hsurj
  -- local statement
  have hloc : ∀ t : ℝ, ∃ κ > 0, ∃ η > 0, ∀ τ ∈ ball t η, ∀ y : ℂ, dist y (g (τ, 0)) < κ →
      ∃ t' b : ℝ, |t' - τ| < s ∧ |b| < s ∧ |b| < c ∧ g (t', b) = y := by
    intro t
    have hm : 0 < min (s / 2) c := by positivity
    have hU : ball t (s / 2) ×ˢ ball (0 : ℝ) (min (s / 2) c) ∈ 𝓝 (t, (0 : ℝ)) :=
      prod_mem_nhds (ball_mem_nhds _ (by positivity)) (ball_mem_nhds _ hm)
    have h1 := image_mem_map (m := g) hU
    rw [hopen t] at h1
    obtain ⟨κ, hκ, hκs⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨η, hη, hηc⟩ := Metric.continuous_iff.1
      (hg.comp (continuous_id.prodMk continuous_const) : Continuous fun τ : ℝ => g (τ, 0)) t
      (κ / 2) (by positivity)
    refine ⟨κ / 2, by positivity, min η (s / 2), by positivity, fun τ hτ y hy => ?_⟩
    have h2 := hηc τ ((mem_ball.1 hτ).trans_le (min_le_left _ _))
    have h3 : y ∈ ball (g (t, 0)) κ := by
      have := dist_triangle y (g (τ, 0)) (g (t, 0))
      have h2' : dist (g (τ, 0)) (g (t, 0)) < κ / 2 := h2
      rw [mem_ball]; linarith
    obtain ⟨⟨t', b⟩, ⟨ht', hb⟩, rfl⟩ := hκs h3
    have h4 : |t' - t| < s / 2 := by simpa [Real.dist_eq] using ht'
    have h5 : |τ - t| < s / 2 := by
      have := (mem_ball.1 hτ).trans_le (min_le_right _ _); rwa [Real.dist_eq] at this
    have h6 : |b| < min (s / 2) c := by simpa [Real.dist_eq] using hb
    refine ⟨t', b, ?_, ?_, h6.trans_le (min_le_right _ _), rfl⟩
    · rw [abs_lt] at *; constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
    · linarith [h6.trans_le (min_le_left _ _)]
  choose κ hκ η hη hloc using hloc
  obtain ⟨F, -, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
    (fun t => ball t (η t)) fun t _ => ball_mem_nhds _ (hη t)
  have hFne : F.Nonempty := by
    obtain ⟨t, ht, -⟩ := mem_iUnion₂.1 (hF ⟨le_rfl, zero_le_one⟩); exact ⟨t, ht⟩
  refine ⟨F.inf' hFne κ, (Finset.lt_inf'_iff _).2 fun t _ => hκ t, fun t y hy => ?_⟩
  -- integer translations
  have hperZ : ∀ (m : ℤ) (t b : ℝ), |b| < c → g (t + m, b) = g (t, b) := by
    intro m t b hb
    have hp : Function.Periodic (fun t => g (t, b)) 1 := fun t => hper t b hb
    simpa using hp.int_mul m t
  have hfr : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨t₀, ht₀, hmem⟩ := mem_iUnion₂.1 (hF hfr)
  have ht : Int.fract t + (⌊t⌋ : ℝ) = t := Int.fract_add_floor t
  have hy' : dist y (g (Int.fract t, 0)) < κ t₀ := by
    rw [← hperZ ⌊t⌋ (Int.fract t) 0 hc0, ht]
    exact hy.trans_le (Finset.inf'_le _ ht₀)
  obtain ⟨t', b, h1, h2, h3, h4⟩ := hloc t₀ _ hmem y hy'
  refine ⟨t' + ⌊t⌋, b, ?_, h2, h3, by rw [hperZ _ _ _ h3, h4]⟩
  have : t' + (⌊t⌋ : ℝ) - t = t' - Int.fract t := by rw [Int.fract]; ring
  rwa [this]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : ℂ → E) (ρ : ℝ) (he : ContDiff ℝ ∞ e)
    (hinj : InjOn e (ball 0 ρ)) (himm : ∀ z ∈ ball (0 : ℂ) ρ, Function.Injective (fderiv ℝ e z))
    (c : ℝ) (hc : 0 < c) (Φ : ℂ × ℂ → E)
    (hΦ : ∀ t b : ℝ, |b| < c → ContDiffAt ℝ ∞ Φ (ccwLoop 1 t, (b : ℂ)) ∧
      Function.Injective (fderiv ℝ Φ (ccwLoop 1 t, (b : ℂ))))
    (g : ℝ × ℝ → ℂ) (hg : Continuous g)
    (hgΦ : ∀ t b : ℝ, |b| < c → g (t, b) ∈ ball (0 : ℂ) ρ ∧
      Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) (s : ℝ) (hs : 0 < s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, ∀ y : ℂ, dist y (g (t, 0)) < κ →
      ∃ t' b : ℝ, |t' - t| < s ∧ |b| < s ∧ |b| < c ∧ g (t', b) = y :=
  exists_real_fibre_preimage_of_lift_aux e ρ he hinj himm c hc Φ hΦ g hg hgΦ s hs
