-- Prove2me | solution 1 for LeblSCV.Shared.circleIntegral_differentiableOn_of_param
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:08:45.580575+00:00
-- url     : https://prove2.me/submissions/f734b440-46c7-4d39-a911-2942f305c7f1

import Mathlib

open MeasureTheory Metric Filter Topology Set Real

namespace F1Aux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

lemma measurable_clm_of_apply {α : Type*} [MeasurableSpace α] {D : α → E →L[ℂ] ℂ}
    (h : ∀ y, Measurable fun a => D a y) : Measurable D := by
  let b := Module.finBasis ℂ E
  have hD : D = fun a => ∑ i, (D a (b i)) • (LinearMap.toContinuousLinearMap (b.coord i)) := by
    funext a
    ext y
    have e1 : D a y = ∑ i, b.repr y i * D a (b i) := by
      conv_lhs => rw [← b.sum_repr y]
      rw [map_sum]; simp only [map_smul, smul_eq_mul]
    rw [e1]
    simp [mul_comm]
  rw [hD]
  exact Finset.measurable_sum _ fun i _ => (h (b i)).smul_const _

/-- Cauchy-estimate bound on the Fréchet derivative. -/
lemma norm_fderiv_le_of_bound {g : E → ℂ} {x : E} {s M : ℝ} (hs : 0 < s)
    (hd : DifferentiableOn ℂ g (closedBall x s)) (hM : ∀ y ∈ closedBall x s, ‖g y‖ ≤ M)
    (hdx : DifferentiableAt ℂ g x) :
    ‖fderiv ℂ g x‖ ≤ M / s := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hs.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 hs.le) fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  set r : ℝ := s / ‖y‖ with hr
  have hr0 : 0 < r := div_pos hs hny
  let φ : ℂ → ℂ := fun τ => g (x + τ • y)
  have hmaps : ∀ τ ∈ closedBall (0 : ℂ) r, x + τ • y ∈ closedBall x s := by
    intro τ hτ
    rw [mem_closedBall, dist_eq_norm] at hτ ⊢
    rw [add_sub_cancel_left, norm_smul]
    simp only [sub_zero] at hτ
    calc ‖τ‖ * ‖y‖ ≤ r * ‖y‖ := by gcongr
      _ = s := by rw [hr]; field_simp
  have hφd : DifferentiableOn ℂ φ (closedBall 0 r) := by
    intro τ hτ
    have h1 : DifferentiableAt ℂ (fun τ : ℂ => x + τ • y) τ :=
      (differentiableAt_const _).add (differentiableAt_id.smul_const y)
    have := (hd _ (hmaps τ hτ))
    exact this.comp τ h1.differentiableWithinAt (fun t ht => hmaps t ht)
  have hdiffcl : DiffContOnCl ℂ φ (ball 0 r) := by
    refine ⟨hφd.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball _ hr0.ne']
    exact hφd.continuousOn
  have hderiv : deriv φ 0 = fderiv ℂ g x y := by
    have h1 : HasDerivAt (fun τ : ℂ => x + τ • y) y 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const y).const_add x
    have h2 : HasFDerivAt g (fderiv ℂ g x) (x + (0:ℂ) • y) := by
      simpa using hdx.hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).deriv
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hdiffcl
    (C := M) (fun τ hτ => hM _ (hmaps τ (sphere_subset_closedBall hτ)))
  rw [hderiv] at hb
  calc ‖fderiv ℂ g x y‖ ≤ M / r := hb
    _ = M / s * ‖y‖ := by rw [hr]; field_simp

/-- A circle integral depending holomorphically on a parameter in a finite-dimensional complex
space is holomorphic in the parameter. -/
theorem circleIntegral_differentiableOn_param {U : Set E} (hU : IsOpen U) {c : ℂ} {R : ℝ}
    {F : E → ℂ → ℂ}
    (hcont : ContinuousOn (fun p : E × ℂ => F p.1 p.2) (U ×ˢ sphere c |R|))
    (hdiff : ∀ ζ ∈ sphere c |R|, DifferentiableOn ℂ (fun x => F x ζ) U) :
    DifferentiableOn ℂ (fun x => ∮ ζ in C(c, R), F x ζ) U := by
  intro x₀ hx₀
  apply DifferentiableAt.differentiableWithinAt
  obtain ⟨s2, hs2, hsub⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  set s : ℝ := s2 / 4 with hs_def
  have hs : 0 < s := by positivity
  have hcl : closedBall x₀ (2 * s) ⊆ U := fun y hy =>
    hsub (lt_of_le_of_lt (mem_closedBall.1 hy) (by rw [hs_def]; linarith))
  -- bound on compact set
  have hK : IsCompact (closedBall x₀ (2 * s) ×ˢ sphere c |R|) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hcont.mono (prod_mono hcl subset_rfl))
  set γ : ℝ → ℂ := circleMap c R
  have hγ : ∀ θ, γ θ ∈ sphere c |R| := fun θ => circleMap_mem_sphere' c R θ
  have hγc : Continuous γ := continuous_circleMap c R
  let G : E → ℝ → ℂ := fun x θ => deriv γ θ • F x (γ θ)
  let G' : E → ℝ → E →L[ℂ] ℂ := fun x θ => deriv γ θ • fderiv ℂ (fun y => F y (γ θ)) x
  have hcontθ : ∀ x ∈ U, Continuous fun θ => F x (γ θ) := by
    intro x hx
    have : Continuous fun θ => (x, γ θ) := continuous_const.prodMk hγc
    exact hcont.comp_continuous this (fun θ => ⟨hx, hγ θ⟩)
  have hderivγ : Continuous (deriv γ) := by
    have : deriv γ = fun θ => circleMap 0 R θ * Complex.I := by
      funext θ; exact deriv_circleMap c R θ
    rw [this]; fun_prop
  have hGcont : ∀ x ∈ U, Continuous (G x) := fun x hx => hderivγ.smul (hcontθ x hx)
  -- the derivative at x₀ is measurable
  have hmeasD : Measurable fun θ => fderiv ℂ (fun y => F y (γ θ)) x₀ := by
    apply measurable_clm_of_apply
    intro y
    -- difference quotients along a sequence
    set δ : ℝ := s / (‖y‖ + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    let t : ℕ → ℂ := fun m => Complex.ofReal (δ / ((m : ℝ) + 1))
    have ht0 : ∀ m, t m ≠ 0 := fun m => by
      simp only [t, ne_eq, Complex.ofReal_eq_zero]; positivity
    have htU : ∀ m, x₀ + t m • y ∈ U := by
      intro m
      apply hcl
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have h1 : ‖t m‖ ≤ δ := by
        simp only [t, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]
        exact div_le_self hδ0.le (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
      calc ‖t m‖ * ‖y‖ ≤ δ * (‖y‖ + 1) := by gcongr; linarith
        _ = s := by rw [hδ]; field_simp
        _ ≤ 2 * s := by linarith
    have httend : Tendsto t atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun m : ℕ => δ / ((m : ℝ) + 1)) atTop (𝓝 0) := by
          have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul δ
          rw [mul_zero] at h
          refine h.congr (fun m => ?_)
          ring
        rw [← Complex.ofReal_zero]
        exact (Complex.continuous_ofReal.tendsto 0).comp this
      · exact Eventually.of_forall ht0
    refine measurable_of_tendsto_metrizable
      (f := fun m θ => (t m)⁻¹ • (F (x₀ + t m • y) (γ θ) - F x₀ (γ θ))) ?_ ?_
    · intro m
      have hc : Continuous fun θ => (t m)⁻¹ • (F (x₀ + t m • y) (γ θ) - F x₀ (γ θ)) :=
        ((hcontθ _ (htU m)).sub (hcontθ _ hx₀)).const_smul (t m)⁻¹
      exact hc.measurable
    · rw [tendsto_pi_nhds]
      intro θ
      have hda : DifferentiableAt ℂ (fun y => F y (γ θ)) x₀ :=
        (hdiff _ (hγ θ)).differentiableAt (hU.mem_nhds hx₀)
      have h1 : HasDerivAt (fun τ : ℂ => F (x₀ + τ • y) (γ θ)) (fderiv ℂ (fun y => F y (γ θ)) x₀ y) 0 := by
        have hl : HasDerivAt (fun τ : ℂ => x₀ + τ • y) y 0 := by
          simpa using ((hasDerivAt_id (0:ℂ)).smul_const y).const_add x₀
        have h2 : HasFDerivAt (fun y => F y (γ θ)) (fderiv ℂ (fun y => F y (γ θ)) x₀)
            (x₀ + (0:ℂ) • y) := by simpa using hda.hasFDerivAt
        exact h2.comp_hasDerivAt 0 hl
      have := h1.tendsto_slope_zero
      simp only [zero_add, zero_smul, add_zero] at this
      exact this.comp httend
  -- apply the parametric differentiation theorem
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioc 0 (2 * π)))
    (F := G) (F' := G') (x₀ := x₀) (bound := fun _ => |R| * (M / s))
    (s := ball x₀ s) (ball_mem_nhds x₀ hs) ?_ ?_ ?_ ?_ ?_ ?_
  · have : (fun x => ∮ ζ in C(c, R), F x ζ) = fun x => ∫ θ in Ioc 0 (2 * π), G x θ := by
      funext x
      simp only [circleIntegral, G]
      rw [intervalIntegral.integral_of_le (by positivity)]
    rw [this]
    exact key.differentiableAt
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact (hGcont x hx).aestronglyMeasurable
  · exact ((hGcont x₀ hx₀).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  · exact (hderivγ.measurable.smul hmeasD).aestronglyMeasurable
  · refine Eventually.of_forall fun θ x hx => ?_
    simp only [G', norm_smul]
    have hdγ : ‖deriv γ θ‖ = |R| := by
      rw [deriv_circleMap]; simp
    rw [hdγ]
    gcongr
    apply norm_fderiv_le_of_bound hs
    · exact (hdiff _ (hγ θ)).mono (fun y hy => hcl (by
        rw [mem_closedBall] at hy ⊢
        have := mem_ball.1 hx
        calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle _ _ _
          _ ≤ s + s := by linarith
          _ = 2 * s := by ring))
    · intro y hy
      have hy2 : y ∈ closedBall x₀ (2 * s) := by
        rw [mem_closedBall] at hy ⊢
        have := mem_ball.1 hx
        calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle _ _ _
          _ ≤ s + s := by linarith
          _ = 2 * s := by ring
      exact hM (y, γ θ) ⟨hy2, hγ θ⟩
    · exact (hdiff _ (hγ θ)).differentiableAt
        (hU.mem_nhds (hsub (lt_of_lt_of_le (mem_ball.1 hx) (by rw [hs_def]; linarith))))
  · exact integrableOn_const (by simp [ENNReal.mul_eq_top]) enorm_ne_top
  · refine Eventually.of_forall fun θ x hx => ?_
    have hxU : x ∈ U := hsub (lt_of_lt_of_le (mem_ball.1 hx) (by rw [hs_def]; linarith))
    have hda : DifferentiableAt ℂ (fun y => F y (γ θ)) x :=
      (hdiff _ (hγ θ)).differentiableAt (hU.mem_nhds hxU)
    exact hda.hasFDerivAt.const_smul (deriv γ θ)

end F1Aux

open F1Aux in
theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {c : ℂ} {R : ℝ}
    {F : E → ℂ → ℂ}
    (hcont : ContinuousOn (fun p : E × ℂ => F p.1 p.2) (U ×ˢ Metric.sphere c |R|))
    (hdiff : ∀ ζ ∈ Metric.sphere c |R|, DifferentiableOn ℂ (fun x => F x ζ) U) :
    DifferentiableOn ℂ (fun x => ∮ ζ in C(c, R), F x ζ) U :=
  F1Aux.circleIntegral_differentiableOn_param hU hcont hdiff
