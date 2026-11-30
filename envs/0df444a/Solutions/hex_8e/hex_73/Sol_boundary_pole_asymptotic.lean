-- Prove2me | solution 1 for boundary_pole_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:41.842946+00:00
-- url     : https://prove2.me/submissions/119a2de4-d46e-4a07-82b8-7d534e8e42e8

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f4.hex_9e.Thm_posDef_open
public import Theorems.hex_26.hex_87.Thm_qform_bdMat
public import Theorems.hex_49.hex_07.Thm_exists_annulus_subset
public import Theorems.hex_dd.hex_2a.Thm_hasDerivAt_radialCurve
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_85.hex_ba.Thm_hasDerivAt_circleCurve


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U)
    {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) {m : ℕ} (V : Set ℂ) (φ : Fin m → ℂ → ℂ)
    (hV : IsOpen V) (hsub : F '' sphere 0 rs ⊆ V) (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) V)
    (hzero : ∀ i, ∀ z ∈ F '' sphere 0 rs, φ i z = 0)
    (hind : ∀ c : Fin m → ℂ, c ≠ 0 → ∃ θ ∈ Icc (0 : ℝ) (2 * π),
        fderiv ℝ (fun z => ∑ i, c i * φ i z) (F (rs * exp (θ * I))) (-I * dAng F rs θ) ≠ 0)
    (C : ℝ) :
    ∀ᶠ r in 𝓝[<] rs, ∀ c : Fin m → ℂ, c ≠ 0 →
      0 < qform (bdMat (fun i => trc F (φ i) r) (fun i => bdDer F (φ i) r) C) c := by
  obtain ⟨a, ha, haV⟩ := exists_annulus_subset F hU hDU hF hrs hV hsub
  have hfd : ∀ i, ContinuousOn (fderiv ℝ (φ i)) V := fun i =>
    (hφ i).continuousOn_fderiv_of_isOpen hV le_rfl
  have hφd : ∀ i, ∀ z ∈ V, HasFDerivAt (φ i) (fderiv ℝ (φ i) z) z := fun i z hz =>
    (((hφ i).differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hz)).hasFDerivAt
  set p : ℝ → ℝ := fun ρ => max a (min ρ rs) with hpdef
  have hp : Continuous p := by fun_prop
  have hpI : ∀ ρ, p ρ ∈ Icc a rs := fun ρ =>
    ⟨le_max_left _ _, max_le ha.2.le (min_le_right _ _)⟩
  have hpid : ∀ ρ ∈ Icc a rs, p ρ = ρ := fun ρ hρ => by
    simp only [hpdef, min_eq_left hρ.2, max_eq_right hρ.1]
  have hU' : ∀ ρ ∈ Icc a rs, ∀ θ : ℝ, (ρ : ℂ) * exp (θ * I) ∈ U := fun ρ hρ θ => hDU (by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos (ha.1.trans_le hρ.1), hρ.2.trans hrs.2])
  set Rf : Fin m → ℝ → ℝ → ℂ := fun i ρ θ =>
    fderiv ℝ (φ i) (F (p ρ * exp (θ * I))) (exp (θ * I) * deriv F (p ρ * exp (θ * I)))
    with hRf
  set Tf : Fin m → ℝ → ℝ → ℂ := fun i ρ θ =>
    fderiv ℝ (φ i) (F (p ρ * exp (θ * I))) (dAng F (p ρ) θ) with hTf
  -- continuity
  have hz : Continuous fun x : ℝ × ℝ => (p x.1 : ℂ) * exp (x.2 * I) := by fun_prop
  have hzU : ∀ x : ℝ × ℝ, (p x.1 : ℂ) * exp (x.2 * I) ∈ U := fun x => hU' _ (hpI _) _
  have hγc : Continuous fun x : ℝ × ℝ => F (p x.1 * exp (x.2 * I)) :=
    hF.continuousOn.comp_continuous hz hzU
  have hγV : ∀ x : ℝ × ℝ, F (p x.1 * exp (x.2 * I)) ∈ V := fun x => haV _ (hpI _) _
  have hdF : Continuous fun x : ℝ × ℝ => deriv F (p x.1 * exp (x.2 * I)) :=
    (hF.deriv hU).continuousOn.comp_continuous hz hzU
  have hRc : ∀ i, Continuous fun x : ℝ × ℝ => Rf i x.1 x.2 := fun i =>
    ((hfd i).comp_continuous hγc hγV).clm_apply ((by fun_prop : Continuous fun x : ℝ × ℝ =>
      exp ((x.2 : ℂ) * I)).mul hdF)
  have hTc : ∀ i, Continuous fun x : ℝ × ℝ => Tf i x.1 x.2 := fun i => by
    refine ((hfd i).comp_continuous hγc hγV).clm_apply ?_
    simp only [dAng]
    exact (by fun_prop : Continuous fun x : ℝ × ℝ => I * (p x.1 : ℂ) * exp ((x.2 : ℂ) * I)).mul hdF
  set H : Fin m → ℝ → ℝ → ℂ := fun i ρ θ => -∫ t in (0 : ℝ)..1, Rf i (ρ + t * (rs - ρ)) θ
    with hHdef
  have hHc : ∀ i, Continuous fun x : ℝ × ℝ => H i x.1 x.2 := fun i => by
    have : Continuous fun q : (ℝ × ℝ) × ℝ => Rf i (q.1.1 + q.2 * (rs - q.1.1)) q.1.2 :=
      (hRc i).comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1 + q.2 * (rs - q.1.1), q.1.2))
        (by fun_prop)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this 0 1).neg
  -- the boundary data in terms of `H`, `Rf`, `Tf`
  have hN : ∀ i, ∀ ρ ∈ Icc a rs, ∀ θ : ℝ,
      fderiv ℝ (φ i) (F (ρ * exp (θ * I))) (-I * dAng F ρ θ) = ρ * Rf i ρ θ := by
    intro i ρ hρ θ
    simp only [hRf, hpid ρ hρ]
    have : -I * dAng F ρ θ = (ρ : ℝ) • (exp (θ * I) * deriv F (ρ * exp (θ * I))) := by
      rw [Complex.real_smul]; unfold dAng; ring_nf; rw [Complex.I_sq]; ring
    rw [this, map_smul, Complex.real_smul]
  have hbd : ∀ i, ∀ ρ ∈ Icc a rs, ∀ θ : ℝ,
      bdDer F (φ i) ρ θ = ρ * Rf i ρ θ - I * Tf i ρ θ := by
    intro i ρ hρ θ
    simp only [bdDer, hN i ρ hρ θ, hTf, hpid ρ hρ]
  have htrc : ∀ i, ∀ ρ ∈ Icc a rs, ∀ θ : ℝ,
      trc F (φ i) ρ θ = ((rs - ρ : ℝ) : ℂ) * H i ρ θ := by
    intro i ρ hρ θ
    set g : ℝ → ℂ := fun t => φ i (F (((ρ + t * (rs - ρ) : ℝ) : ℂ) * exp (θ * I))) with hg
    set g' : ℝ → ℂ := fun t => ((rs - ρ : ℝ) : ℂ) * Rf i (ρ + t * (rs - ρ)) θ with hg'
    have hsI : ∀ t ∈ uIcc (0 : ℝ) 1, ρ + t * (rs - ρ) ∈ Icc a rs := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      constructor <;> nlinarith [hρ.1, hρ.2, ht.1, ht.2]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t ht
      have hs := hsI t ht
      have h1 : HasDerivAt (fun t : ℝ => ρ + t * (rs - ρ)) (rs - ρ) t := by
        simpa using ((hasDerivAt_id t).mul_const (rs - ρ)).const_add ρ
      have h2 := hasDerivAt_radialCurve F hU hF (hU' _ hs θ)
      have h3 := (hφd i _ (haV _ hs θ)).comp_hasDerivAt _ h2
      have h4 := h3.scomp t h1
      refine (fun {f₁ f₂ d₁ d₂ x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivAt f₂ d₂ x) =>
        (by subst ef; subst ed; exact h : HasDerivAt f₁ d₁ x)) ?_ ?_ h4
      · rw [hg]
        funext x
        simp [Function.comp_def]
      · rw [hg']
        simp [hRf, hpid _ hs, Complex.real_smul]
    have hint : IntervalIntegrable g' MeasureTheory.volume 0 1 :=
      (continuous_const.mul ((hRc i).comp (f := fun t : ℝ => (ρ + t * (rs - ρ), θ))
        (by fun_prop))).intervalIntegrable _ _
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hg1 : g 1 = 0 := by
      simp only [hg, one_mul, add_sub_cancel]
      exact hzero i _ ⟨_, by simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hrs.1], rfl⟩
    have hg0 : g 0 = trc F (φ i) ρ θ := by simp [hg, trc]
    rw [hg1, hg0, hg', intervalIntegral.integral_const_mul] at hFTC
    simp only [hHdef]
    linear_combination hFTC
  have hT0 : ∀ i, ∀ θ : ℝ, Tf i rs θ = 0 := by
    intro i θ
    have hrsI : rs ∈ Icc a rs := ⟨ha.2.le, le_rfl⟩
    simp only [hTf, hpid rs hrsI]
    have h1 := (hφd i _ (haV _ hrsI θ)).comp_hasDerivAt θ
      (hasDerivAt_circleCurve F hU hF (hU' _ hrsI θ))
    have h0 : (φ i ∘ fun t : ℝ => F (rs * exp (t * I))) = fun _ => 0 := by
      funext t
      exact hzero i _ ⟨_, by simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hrs.1], rfl⟩
    rw [h0] at h1
    exact h1.unique (hasDerivAt_const θ 0)
  have hH0 : ∀ i, ∀ θ : ℝ, H i rs θ = -Rf i rs θ := by
    intro i θ
    simp [hHdef]
  -- the rescaled matrix
  set Bm : ℝ → Fin m → Fin m → ℂ := fun ρ => bdMat (fun i θ => H i ρ θ)
    (fun j θ => ρ * Rf j ρ θ - I * Tf j ρ θ) (C * (rs - ρ)) with hBm
  have hBc : ∀ i j, Continuous fun ρ => Bm ρ i j := by
    intro i j
    simp only [hBm, bdMat]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
    have hc1 : Continuous fun x : ℝ × ℝ => conj (H i x.1 x.2) :=
      Complex.continuous_conj.comp (hHc i)
    have := hHc j
    have := hRc j
    have := hTc j
    have : Continuous fun x : ℝ × ℝ => -(conj (H i x.1 x.2) *
        ((x.1 : ℂ) * Rf j x.1 x.2 - I * Tf j x.1 x.2)) -
        ((C * (rs - x.1) : ℝ) : ℂ) * (conj (H i x.1 x.2) * H j x.1 x.2) := by fun_prop
    exact this
  -- factorization `A(ρ) = (r_* - ρ) B(ρ)`
  have hfac : ∀ ρ ∈ Icc a rs, bdMat (fun i => trc F (φ i) ρ) (fun i => bdDer F (φ i) ρ) C =
      fun i j => ((rs - ρ : ℝ) : ℂ) * Bm ρ i j := by
    intro ρ hρ
    funext i j
    simp only [bdMat, hBm, htrc _ ρ hρ, hbd _ ρ hρ]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [map_mul, Complex.conj_ofReal]
    push_cast; ring
  have hqs : ∀ (t : ℝ) (A : Fin m → Fin m → ℂ) (c : Fin m → ℂ),
      qform (fun i j => (t : ℂ) * A i j) c = t * qform A c := by
    intro t A c
    unfold qform
    have : ∑ i, ∑ j, conj (c i) * ((t : ℂ) * A i j) * c j =
        (t : ℂ) * ∑ i, ∑ j, conj (c i) * A i j * c j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, Complex.re_ofReal_mul]
  -- positive definiteness at `r_*`
  have hrsI : rs ∈ Icc a rs := ⟨ha.2.le, le_rfl⟩
  have hpos0 : ∀ c : Fin m → ℂ, c ≠ 0 → 0 < qform (Bm rs) c := by
    intro c hc
    obtain ⟨θ0, hθ0, hne⟩ := hind c hc
    set S : ℝ → ℂ := fun θ => ∑ i, c i * Rf i rs θ with hS
    have hSc : Continuous S := continuous_finset_sum _ fun i _ =>
      continuous_const.mul ((hRc i).comp (f := fun θ : ℝ => (rs, θ)) (by fun_prop))
    have hcH : ∀ i, Continuous fun θ => H i rs θ := fun i =>
      (hHc i).comp (f := fun θ : ℝ => (rs, θ)) (by fun_prop)
    have hcD : ∀ j, Continuous fun θ => (rs : ℂ) * Rf j rs θ - I * Tf j rs θ := fun j =>
      (continuous_const.mul ((hRc j).comp (f := fun θ : ℝ => (rs, θ)) (by fun_prop))).sub
        (continuous_const.mul ((hTc j).comp (f := fun θ : ℝ => (rs, θ)) (by fun_prop)))
    simp only [hBm]
    rw [qform_bdMat _ _ hcH hcD]
    have hpt : ∀ θ, conj (∑ i, c i * H i rs θ) *
        ∑ j, c j * ((rs : ℂ) * Rf j rs θ - I * Tf j rs θ) =
        -(rs : ℂ) * ((‖S θ‖ ^ 2 : ℝ) : ℂ) := by
      intro θ
      simp only [hH0, hT0, mul_zero, sub_zero]
      rw [show ∑ i, c i * -Rf i rs θ = -S θ by simp [hS, Finset.sum_neg_distrib],
        show ∑ j, c j * ((rs : ℂ) * Rf j rs θ) = (rs : ℂ) * S θ by
          simp only [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_neg]; ring
    have hint : ∫ θ in (0 : ℝ)..(2 * π), conj (∑ i, c i * H i rs θ) *
        ∑ j, c j * ((rs : ℂ) * Rf j rs θ - I * Tf j rs θ) =
        -(rs : ℂ) * ((∫ θ in (0 : ℝ)..(2 * π), ‖S θ‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hpt]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [hint]
    have hSne : S θ0 ≠ 0 := by
      intro h0
      apply hne
      have hγV0 : F (rs * exp (θ0 * I)) ∈ V := haV _ hrsI θ0
      have hsum : HasFDerivAt (fun z => ∑ i, c i * φ i z)
          (∑ i, c i • fderiv ℝ (φ i) (F (rs * exp (θ0 * I)))) (F (rs * exp (θ0 * I))) :=
        HasFDerivAt.fun_sum fun i _ => (hφd i _ hγV0).const_mul (c i)
      rw [hsum.fderiv]
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
        Pi.smul_apply, smul_eq_mul]
      simp_rw [hN _ rs hrsI θ0]
      have : ∑ i, c i * ((rs : ℂ) * Rf i rs θ0) = (rs : ℂ) * S θ0 := by
        simp only [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, h0, mul_zero]
    have hSpos : 0 < ∫ θ in (0 : ℝ)..(2 * π), ‖S θ‖ ^ 2 := by
      refine intervalIntegral.integral_pos (by positivity) (hSc.norm.pow 2).continuousOn
        (fun _ _ => by positivity) ⟨θ0, hθ0, ?_⟩
      have := norm_pos_iff.2 hSne
      positivity
    rw [show -(rs : ℂ) * ((∫ θ in (0 : ℝ)..(2 * π), ‖S θ‖ ^ 2 : ℝ) : ℂ) =
        ((-(rs * ∫ θ in (0 : ℝ)..(2 * π), ‖S θ‖ ^ 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re, sub_self, mul_zero, zero_mul, sub_zero, neg_neg]
    exact mul_pos hrs.1 hSpos
  obtain ⟨η, hη, hB⟩ := posDef_open _ hpos0
  have hev : ∀ᶠ ρ in 𝓝[<] rs, ∀ i j, ‖Bm ρ i j - Bm rs i j‖ < η := by
    simp only [Filter.eventually_all]
    intro i j
    have h1 := ((hBc i j).tendsto rs).mono_left (nhdsWithin_le_nhds (s := Iio rs))
    have h2 := (Metric.tendsto_nhds.1 h1) η hη
    simpa [dist_eq_norm] using h2
  filter_upwards [hev, Ioo_mem_nhdsLT ha.2] with ρ hρ hρI c hc
  rw [hfac ρ ⟨hρI.1.le, hρI.2.le⟩, hqs]
  exact mul_pos (by linarith [hρI.2]) (hB _ hρ c hc)
