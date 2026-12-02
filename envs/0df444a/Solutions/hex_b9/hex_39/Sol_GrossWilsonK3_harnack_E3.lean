-- Prove2me | solution 1 for GrossWilsonK3.harnack_E3
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T11:13:43.482427+00:00
-- url     : https://prove2.me/submissions/02afc268-8bca-4cf0-b00d-cd9e9a5f5456

import Mathlib

open Metric MeasureTheory Filter Topology Laplacian InnerProductSpace
open scoped ENNReal NNReal Real BigOperators

section HarnackE3Helpers

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def eBasis : OrthonormalBasis (Fin 3) ℝ E3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

private lemma eBasis_apply (i j : Fin 3) : (eBasis i) j = if j = i then 1 else 0 := by
  dsimp [eBasis]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

private lemma eBasis_inner (x : E3) (i : Fin 3) : inner ℝ (eBasis i) x = x i := by
  dsimp [eBasis]
  simp [EuclideanSpace.inner_single_left]

private lemma eBasis_repr (x : E3) : x = x 0 • eBasis 0 + x 1 • eBasis 1 + x 2 • eBasis 2 := by
  ext j
  fin_cases j <;> simp [eBasis_apply]

private lemma norm_sq_E3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma inner_E3 (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  conv_lhs => rw [eBasis_repr x]
  simp only [inner_add_left, inner_smul_left, eBasis_inner, starRingEnd_apply, star_trivial]

private lemma hasFDerivAt_coord (i : Fin 3) (x : E3) :
    HasFDerivAt (fun y : E3 => y i) (innerSL ℝ (eBasis i)) x := by
  have hfn : (fun y : E3 => y i) = fun y : E3 => (innerSL ℝ (eBasis i)) y := by
    ext y
    exact (eBasis_inner y i).symm
  rw [hfn]
  exact (innerSL ℝ (eBasis i)).hasFDerivAt

/-! ### Part 1: Directional 2nd Derivative & Weak Maximum Principle -/

private lemma iteratedFDeriv_two_diag_eq_iteratedDeriv {f : E3 → ℝ} {y v : E3}
    (hf : ContDiffAt ℝ 2 f y) :
    iteratedFDeriv ℝ 2 f y ![v, v] = iteratedDeriv 2 (fun t : ℝ => f (y + t • v)) 0 := by
  rw [iteratedFDeriv_two_apply]
  obtain ⟨f', ⟨u, hu, hfu⟩, hf'_cd⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  let φ : ℝ → ℝ := fun t => f (y + t • v)
  have hcont_line : ContinuousAt (fun t : ℝ => y + t • v) 0 := by fun_prop
  have hu0 : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • v ∈ u := by
    have hu' : u ∈ 𝓝 (y + (0 : ℝ) • v) := by simpa using hu
    exact hcont_line.preimage_mem_nhds hu'
  have hderiv_ev : deriv φ =ᶠ[𝓝 (0 : ℝ)] fun t => (ContinuousLinearMap.apply ℝ ℝ v) (f' (y + t • v)) := by
    filter_upwards [hu0] with t ht
    have hline : HasDerivAt (fun s : ℝ => y + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    have hcomp : HasDerivAt φ (f' (y + t • v) v) t := (hfu (y + t • v) ht).comp_hasDerivAt t hline
    exact hcomp.deriv
  have hdf' : DifferentiableAt ℝ f' y := hf'_cd.differentiableAt one_ne_zero
  have hline0 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hf'_eq : f' =ᶠ[𝓝 y] fderiv ℝ f := by
    filter_upwards [hu] with z hz
    exact (hfu z hz).fderiv.symm
  have hfd_eq : fderiv ℝ f' y = fderiv ℝ (fderiv ℝ f) y := hf'_eq.fderiv_eq
  have hg : HasDerivAt (fun t : ℝ => (ContinuousLinearMap.apply ℝ ℝ v) (f' (y + t • v)))
      ((ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ f' y v)) 0 := by
    have h0 : HasFDerivAt f' (fderiv ℝ f' y) (y + (0 : ℝ) • v) := by
      simpa using hdf'.hasFDerivAt
    have h1 := h0.comp_hasDerivAt 0 hline0
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h1
  have hg' : HasDerivAt (deriv φ) (fderiv ℝ (fderiv ℝ f) y v v) 0 := by
    rw [hfd_eq] at hg
    exact hg.congr_of_eventuallyEq hderiv_ev
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hg'.deriv.symm

private lemma iteratedDeriv_two_nonpos_of_isLocalMax {φ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ 2 φ 0) (hmax : IsLocalMax φ 0) :
    iteratedDeriv 2 φ 0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd0 : deriv φ 0 = 0 := hmax.deriv_eq_zero
  obtain ⟨φ', ⟨u, hu, hφu⟩, hφ'_cd⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hφ
  have hφ'_diff : DifferentiableAt ℝ φ' 0 := hφ'_cd.differentiableAt one_ne_zero
  have hφ'_ev : (fun t => φ' t 1) =ᶠ[𝓝 (0 : ℝ)] deriv φ := by
    filter_upwards [hu] with t ht
    exact ((hφu t ht).hasDerivAt).deriv.symm
  have hdd_eq : deriv (fun t => φ' t 1) =ᶠ[𝓝 (0 : ℝ)] deriv (deriv φ) :=
    hφ'_ev.deriv
  have hhas : HasDerivAt (fun t => φ' t 1) (fderiv ℝ φ' 0 1 1) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp 0 hφ'_diff.hasFDerivAt).hasDerivAt
  have hdd' : HasDerivAt (deriv φ) (fderiv ℝ φ' 0 1 1) 0 :=
    hhas.congr_of_eventuallyEq hφ'_ev.symm
  have hdd : HasDerivAt (deriv φ) (iteratedDeriv 2 φ 0) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdd'.deriv]
    exact hdd'
  have hev_deriv : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv φ t := by
    have hslope := hdd.tendsto_slope_zero
    rw [hd0] at hslope
    have hpos_slope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ • (deriv φ (0 + t) - 0) :=
      hslope.eventually (Ioi_mem_nhds hpos)
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * deriv φ t := by
      filter_upwards [nhdsWithin_mono 0 (fun t ht => ne_of_gt ht) hpos_slope] with t ht
      simpa [smul_eq_mul, zero_add, sub_zero] using ht
    filter_upwards [self_mem_nhdsWithin, hmem] with t (ht0 : 0 < t) ht1
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht0)).mp ht1
  have hdiff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ t := by
    filter_upwards [hu] with t ht
    exact (hφu t ht).differentiableAt
  obtain ⟨δ, hδ0, hδ_prop⟩ :=
    Metric.eventually_nhds_iff.mp ((eventually_nhdsWithin_iff.mp hev_deriv).and (hdiff_ev.and hmax))
  have hdiff_Icc : ∀ s ∈ Set.Icc (0 : ℝ) (δ / 2), DifferentiableAt ℝ φ s := fun s hs =>
    (hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])).2.1
  have hcont_Icc : ContinuousOn φ (Set.Icc 0 (δ / 2)) :=
    fun s hs => (hdiff_Icc s hs).continuousAt.continuousWithinAt
  have hderiv_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) (δ / 2), HasDerivAt φ (deriv φ s) s := fun s hs =>
    (hdiff_Icc s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
  obtain ⟨c, hc, hslope_eq⟩ :=
    exists_hasDerivAt_eq_slope φ (deriv φ) (by linarith : (0 : ℝ) < δ / 2) hcont_Icc hderiv_Ioo
  have hc_pos : 0 < deriv φ c :=
    (hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2])).1 hc.1
  have hδ2_le : φ (δ / 2) ≤ φ 0 :=
    (hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < δ / 2)]; linarith)).2.2
  have hslope_le : (φ (δ / 2) - φ 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ2_le) (by linarith)
  linarith

private lemma laplacian_nonpos_of_isLocalMax {g : E3 → ℝ} {y : E3}
    (hg : ContDiffAt ℝ 2 g y) (hmax : IsLocalMax g y) :
    Δ g y ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g eBasis]
  refine Finset.sum_nonpos fun i _ => ?_
  rw [iteratedFDeriv_two_diag_eq_iteratedDeriv hg]
  refine iteratedDeriv_two_nonpos_of_isLocalMax ?_ ?_
  · have hg0 : ContDiffAt ℝ 2 g (y + (0 : ℝ) • eBasis i) := by simpa using hg
    exact hg0.comp 0 (by fun_prop)
  · have hcont : ContinuousAt (fun t : ℝ => y + t • eBasis i) 0 := by fun_prop
    have hmax0 : ∀ᶠ z in 𝓝 y, g z ≤ g y := hmax
    have hmax0' : ∀ᶠ z in 𝓝 (y + (0 : ℝ) • eBasis i), g z ≤ g y := by
      simpa using hmax0
    have hmax1 : ∀ᶠ t : ℝ in 𝓝 0, g (y + t • eBasis i) ≤ g (y + (0 : ℝ) • eBasis i) := by
      simpa using hcont.tendsto.eventually hmax0'
    exact hmax1

private lemma contDiff_norm_sq_E3 : ContDiff ℝ 2 (fun y : E3 => ‖y‖ ^ 2) := by
  have heq : (fun y : E3 => ‖y‖ ^ 2) = fun y => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 :=
    funext norm_sq_E3
  rw [heq]
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 2 (fun y : E3 => y i) := fun i => by
    have hfn : (fun y : E3 => y i) = ⇑(innerSL ℝ (eBasis i)) := by
      ext y; exact (eBasis_inner y i).symm
    rw [hfn]
    exact (innerSL ℝ (eBasis i)).contDiff
  exact (((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2)

private lemma laplacian_norm_sq_E3 (y : E3) : Δ (fun z : E3 => ‖z‖ ^ 2) y = 6 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ eBasis]
  have hterm : ∀ i : Fin 3, iteratedFDeriv ℝ 2 (fun z : E3 => ‖z‖ ^ 2) y ![eBasis i, eBasis i] = 2 := by
    intro i
    rw [iteratedFDeriv_two_diag_eq_iteratedDeriv contDiff_norm_sq_E3.contDiffAt]
    have hquad : (fun t : ℝ => ‖y + t • eBasis i‖ ^ 2) = fun t => ‖y‖ ^ 2 + 2 * y i * t + t ^ 2 := by
      ext t
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        eBasis.orthonormal.norm_eq_one, real_inner_self_eq_norm_sq, one_pow, mul_one,
        eBasis_inner, starRingEnd_apply, star_trivial]
      rw [real_inner_comm (eBasis i) y, eBasis_inner]
      ring
    rw [hquad]
    have hd1 : deriv (fun t : ℝ => ‖y‖ ^ 2 + 2 * y i * t + t ^ 2) = fun t => 2 * y i + 2 * t := by
      ext t
      have h1 : HasDerivAt (fun s : ℝ => ‖y‖ ^ 2 + 2 * y i * s + s ^ 2) (2 * y i + 2 * t) t := by
        have ha := ((hasDerivAt_id t).const_mul (2 * y i)).const_add (‖y‖ ^ 2)
        have hb := ha.add (hasDerivAt_pow 2 t)
        exact hb.congr_deriv (by ring)
      exact h1.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hd2 : HasDerivAt (fun t : ℝ => 2 * y i + 2 * t) 2 0 := by
      have ha := ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * y i)
      exact ha.congr_deriv (by ring)
    exact hd2.deriv
  simp [hterm]
  norm_num

private lemma harmonic_le_zero_of_boundary_zero {r : ℝ} (hr : 0 < r) {h : E3 → ℝ}
    (hh_harm : HarmonicOnNhd h (ball 0 r)) (hh_cont : ContinuousOn h (closedBall 0 r))
    (hh_bd : ∀ z ∈ sphere (0 : E3) r, h z = 0) :
    ∀ y ∈ ball (0 : E3) r, h y ≤ 0 := by
  intro y hy
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε : ℝ := δ / r ^ 2
  have hε : 0 < ε := div_pos hδ (sq_pos_of_pos hr)
  have hcomp : IsCompact (closedBall (0 : E3) r) := isCompact_closedBall 0 r
  have hne : (closedBall (0 : E3) r).Nonempty := ⟨0, mem_closedBall_self hr.le⟩
  let g : E3 → ℝ := fun z => h z + ε * ‖z‖ ^ 2
  have hg_cont : ContinuousOn g (closedBall (0 : E3) r) :=
    hh_cont.add (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := hcomp.exists_isMaxOn hne hg_cont
  have hy₀_not_ball : y₀ ∉ ball (0 : E3) r := by
    intro hy₀_ball
    have hg_lmax : IsLocalMax g y₀ :=
      hy₀_max.isLocalMax (Filter.mem_of_superset (isOpen_ball.mem_nhds hy₀_ball) ball_subset_closedBall)
    have hh_at : HarmonicAt h y₀ := hh_harm y₀ hy₀_ball
    have hg_c2 : ContDiffAt ℝ 2 g y₀ :=
      hh_at.1.add (contDiff_const.mul contDiff_norm_sq_E3).contDiffAt
    have hle0 : Δ g y₀ ≤ 0 := laplacian_nonpos_of_isLocalMax hg_c2 hg_lmax
    have hΔh : Δ h y₀ = 0 := hh_at.2.eq_of_nhds
    have hΔg : Δ g y₀ = Δ h y₀ + ε * Δ (fun z : E3 => ‖z‖ ^ 2) y₀ := by
      have h1 : ContDiffAt ℝ 2 (ε • fun z : E3 => ‖z‖ ^ 2) y₀ :=
        (contDiff_const.mul contDiff_norm_sq_E3).contDiffAt
      change Δ (h + (ε • fun z : E3 => ‖z‖ ^ 2)) y₀ = _
      rw [hh_at.1.laplacian_add h1, laplacian_smul ε contDiff_norm_sq_E3.contDiffAt, smul_eq_mul]
    rw [hΔg, hΔh, laplacian_norm_sq_E3, zero_add] at hle0
    linarith
  have hy₀_sphere : y₀ ∈ sphere (0 : E3) r := by
    rw [mem_closedBall] at hy₀_mem
    rw [mem_ball, not_lt] at hy₀_not_ball
    exact mem_sphere.mpr (le_antisymm hy₀_mem hy₀_not_ball)
  have hgy : g y ≤ g y₀ := hy₀_max (ball_subset_closedBall hy)
  have hgy₀ : g y₀ = δ := by
    dsimp [g, ε]
    rw [hh_bd y₀ hy₀_sphere]
    have hn : ‖y₀‖ = r := by simpa [dist_zero_right] using mem_sphere.mp hy₀_sphere
    rw [hn, zero_add]
    field_simp
  have hy_pos : 0 ≤ ε * ‖y‖ ^ 2 := by positivity
  linarith [show h y ≤ g y from le_add_of_nonneg_right hy_pos]

private lemma harmonic_eq_zero_of_boundary_zero {r : ℝ} (hr : 0 < r) {h : E3 → ℝ}
    (hh_harm : HarmonicOnNhd h (ball 0 r)) (hh_cont : ContinuousOn h (closedBall 0 r))
    (hh_bd : ∀ z ∈ sphere (0 : E3) r, h z = 0) :
    ∀ y ∈ ball (0 : E3) r, h y = 0 := by
  intro y hy
  have h1 : h y ≤ 0 := harmonic_le_zero_of_boundary_zero hr hh_harm hh_cont hh_bd y hy
  have h2 : (-h) y ≤ 0 := harmonic_le_zero_of_boundary_zero hr hh_harm.neg hh_cont.neg
    (fun z hz => by simp [hh_bd z hz]) y hy
  have h2' : -h y ≤ 0 := h2
  linarith

/-! ### Part 2: Spherical Measure, Sphere Average, and Isometry Invariance -/

private noncomputable def spherePt (p : ℝ × ℝ) : E3 :=
  (Real.sin p.1 * Real.cos p.2) • eBasis 0 +
    (Real.sin p.1 * Real.sin p.2) • eBasis 1 +
    (Real.cos p.1) • eBasis 2

private lemma spherePt_apply (p : ℝ × ℝ) :
    (spherePt p) 0 = Real.sin p.1 * Real.cos p.2 ∧
    (spherePt p) 1 = Real.sin p.1 * Real.sin p.2 ∧
    (spherePt p) 2 = Real.cos p.1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [spherePt, eBasis_apply]

private lemma continuous_spherePt : Continuous spherePt := by
  unfold spherePt
  fun_prop

private lemma norm_spherePt (p : ℝ × ℝ) : ‖spherePt p‖ = 1 := by
  have hsq : ‖spherePt p‖ ^ 2 = 1 := by
    rw [norm_sq_E3]
    rcases spherePt_apply p with ⟨h0, h1, h2⟩
    rw [h0, h1, h2]
    calc (Real.sin p.1 * Real.cos p.2) ^ 2 + (Real.sin p.1 * Real.sin p.2) ^ 2 + Real.cos p.1 ^ 2
        = Real.sin p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) + Real.cos p.1 ^ 2 := by ring
      _ = Real.sin p.1 ^ 2 * 1 + Real.cos p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = 1 := by rw [mul_one, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (spherePt p)]

private noncomputable def μS : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Icc 0 Real.pi)).prod (volume.restrict (Set.Icc 0 (2 * Real.pi)))

private instance : IsFiniteMeasure μS := by
  dsimp [μS]
  infer_instance

private noncomputable def sphereAvg (g : E3 → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ p, g (spherePt p) * Real.sin p.1 ∂μS

private lemma sphereAvg_const (a : ℝ) : sphereAvg (fun _ => a) = a := by
  dsimp [sphereAvg, μS]
  have hint : ∫ p : ℝ × ℝ, a * Real.sin p.1
      ∂((volume.restrict (Set.Icc 0 Real.pi)).prod (volume.restrict (Set.Icc 0 (2 * Real.pi)))) =
      (∫ θ in Set.Icc (0 : ℝ) Real.pi, a * Real.sin θ) *
        (∫ _ in Set.Icc (0 : ℝ) (2 * Real.pi), (1 : ℝ)) := by
    have h := integral_prod_mul (μ := volume.restrict (Set.Icc (0 : ℝ) Real.pi))
      (ν := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))
      (fun θ => a * Real.sin θ) (fun _ => (1 : ℝ))
    simpa using h
  rw [hint]
  have hsin : ∫ θ in Set.Icc (0 : ℝ) Real.pi, a * Real.sin θ = 2 * a := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_const_mul, integral_sin]
    simp; ring
  have hphi : ∫ _ in Set.Icc (0 : ℝ) (2 * Real.pi), (1 : ℝ) = 2 * Real.pi := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
    simp
  rw [hsin, hphi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private noncomputable def e3Prod : E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

private lemma e3Prod_mp : MeasurePreserving e3Prod volume volume := by
  dsimp [e3Prod]
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (measurePreserving_piFinSuccAbove _ 0)).trans ?_
  exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)

private lemma e3Prod_apply (v : E3) : e3Prod v = (v 0, (v 1, v 2)) := rfl

private noncomputable def B_box : Set E3 :=
  {v | v 0 ∈ Set.Ioo 0 1 ∧ v 1 ∈ Set.Ioo 0 Real.pi ∧ v 2 ∈ Set.Ioo 0 (2 * Real.pi)}

private lemma B_box_open : IsOpen B_box := by
  dsimp [B_box]
  have hc : ∀ i : Fin 3, Continuous (fun v : E3 => v i) := fun i => by
    have hfn : (fun v : E3 => v i) = ⇑(innerSL ℝ (eBasis i)) := by
      ext y; exact (eBasis_inner y i).symm
    rw [hfn]
    exact (innerSL ℝ (eBasis i)).continuous
  exact (isOpen_Ioo.preimage (hc 0)).inter ((isOpen_Ioo.preimage (hc 1)).inter (isOpen_Ioo.preimage (hc 2)))

private noncomputable def sphMap (v : E3) : E3 := v 0 • spherePt (v 1, v 2)

private lemma sphMap_injOn : Set.InjOn sphMap B_box := by
  intro v hv w hw heq
  rcases hv with ⟨hv0, hv1, hv2⟩
  rcases hw with ⟨hw0, hw1, hw2⟩
  have hn : ‖sphMap v‖ = ‖sphMap w‖ := congrArg norm heq
  simp only [sphMap, norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hv0.1.le,
    Real.norm_of_nonneg hw0.1.le] at hn
  have hpt : spherePt (v 1, v 2) = spherePt (w 1, w 2) := by
    have h0' : sphMap v = sphMap w := heq
    dsimp [sphMap] at h0'
    rw [hn] at h0'
    exact smul_right_injective E3 hw0.1.ne' h0'
  have hcos : Real.cos (v 1) = Real.cos (w 1) := by
    have hc := congrArg (fun z : E3 => z 2) hpt
    simpa [(spherePt_apply _).2.2] using hc
  have h1eq : v 1 = w 1 :=
    Real.injOn_cos ⟨hv1.1.le, hv1.2.le⟩ ⟨hw1.1.le, hw1.2.le⟩ hcos
  have hsin_pos : 0 < Real.sin (v 1) := Real.sin_pos_of_pos_of_lt_pi hv1.1 hv1.2
  have hcos2 : Real.cos (v 2) = Real.cos (w 2) := by
    have h0c := congrArg (fun z : E3 => z 0) hpt
    simp only [(spherePt_apply _).1, h1eq] at h0c
    have hsinw : Real.sin (w 1) ≠ 0 := by rw [← h1eq]; exact hsin_pos.ne'
    exact mul_left_cancel₀ hsinw h0c
  have hsin2 : Real.sin (v 2) = Real.sin (w 2) := by
    have h1c := congrArg (fun z : E3 => z 1) hpt
    simp only [(spherePt_apply _).2.1, h1eq] at h1c
    have hsinw : Real.sin (w 1) ≠ 0 := by rw [← h1eq]; exact hsin_pos.ne'
    exact mul_left_cancel₀ hsinw h1c
  have h2eq : v 2 = w 2 := by
    by_cases hs : 0 ≤ Real.sin (v 2)
    · have hv_pi : v 2 ≤ Real.pi := by
        by_contra hlt
        push Not at hlt
        have hsneg : Real.sin (v 2) < 0 := by
          have := Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hv2.2)
            (by linarith : -(Real.pi) < v 2 - 2 * Real.pi)
          simpa using this
        linarith
      have hw_pi : w 2 ≤ Real.pi := by
        by_contra hlt
        push Not at hlt
        have hsneg : Real.sin (w 2) < 0 := by
          have := Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hw2.2)
            (by linarith : -(Real.pi) < w 2 - 2 * Real.pi)
          simpa using this
        linarith
      exact Real.injOn_cos ⟨hv2.1.le, hv_pi⟩ ⟨hw2.1.le, hw_pi⟩ hcos2
    · push Not at hs
      have hv_ge : Real.pi ≤ v 2 := by
        by_contra hlt
        push Not at hlt
        have := Real.sin_pos_of_pos_of_lt_pi hv2.1 hlt
        linarith
      have hw_ge : Real.pi ≤ w 2 := by
        by_contra hlt
        push Not at hlt
        have := Real.sin_pos_of_pos_of_lt_pi hw2.1 hlt
        linarith
      have hinj := Real.injOn_cos
        (show 2 * Real.pi - v 2 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [hv2.2])
        (show 2 * Real.pi - w 2 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [hw2.2])
        (by simpa [Real.cos_two_pi_sub] using hcos2)
      linarith
  ext i
  fin_cases i
  · exact hn
  · exact h1eq
  · exact h2eq

private noncomputable def sphJac (v : E3) : E3 →L[ℝ] E3 :=
  let θ := v 1
  let φ := v 2
  let u := spherePt (θ, φ)
  let dθ : E3 := (Real.cos θ * Real.cos φ) • eBasis 0 +
    (Real.cos θ * Real.sin φ) • eBasis 1 + (-Real.sin θ) • eBasis 2
  let dφ : E3 := (-Real.sin θ * Real.sin φ) • eBasis 0 +
    (Real.sin θ * Real.cos φ) • eBasis 1
  (innerSL ℝ (eBasis 0)).smulRight u +
    (innerSL ℝ (eBasis 1)).smulRight (v 0 • dθ) +
    (innerSL ℝ (eBasis 2)).smulRight (v 0 • dφ)

private lemma hasFDerivAt_sphMap (v : E3) : HasFDerivAt sphMap (sphJac v) v := by
  have hc0 : HasFDerivAt (fun y : E3 => y 0) (innerSL ℝ (eBasis 0)) v := hasFDerivAt_coord 0 v
  have hc1 : HasFDerivAt (fun y : E3 => y 1) (innerSL ℝ (eBasis 1)) v := hasFDerivAt_coord 1 v
  have hc2 : HasFDerivAt (fun y : E3 => y 2) (innerSL ℝ (eBasis 2)) v := hasFDerivAt_coord 2 v
  have hsin1 := hc1.sin
  have hcos1 := hc1.cos
  have hsin2 := hc2.sin
  have hcos2 := hc2.cos
  have ha0 : HasFDerivAt (fun y : E3 => y 0 * (Real.sin (y 1) * Real.cos (y 2)))
      ((v 0 * Real.sin (v 1)) • (-(Real.sin (v 2)) • innerSL ℝ (eBasis 2)) +
        (v 0 * Real.cos (v 2)) • (Real.cos (v 1) • innerSL ℝ (eBasis 1)) +
        (Real.sin (v 1) * Real.cos (v 2)) • innerSL ℝ (eBasis 0)) v := by
    have hmul12 := hsin1.mul hcos2
    have htot := hc0.mul hmul12
    refine htot.congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  have ha1 : HasFDerivAt (fun y : E3 => y 0 * (Real.sin (y 1) * Real.sin (y 2)))
      ((v 0 * Real.sin (v 1)) • (Real.cos (v 2) • innerSL ℝ (eBasis 2)) +
        (v 0 * Real.sin (v 2)) • (Real.cos (v 1) • innerSL ℝ (eBasis 1)) +
        (Real.sin (v 1) * Real.sin (v 2)) • innerSL ℝ (eBasis 0)) v := by
    have hmul12 := hsin1.mul hsin2
    have htot := hc0.mul hmul12
    refine htot.congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  have ha2 : HasFDerivAt (fun y : E3 => y 0 * Real.cos (y 1))
      (v 0 • (-Real.sin (v 1) • innerSL ℝ (eBasis 1)) + Real.cos (v 1) • innerSL ℝ (eBasis 0)) v := by
    have htot := hc0.mul hcos1
    refine htot.congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul]
  have heq : sphMap = fun y : E3 =>
      (y 0 * (Real.sin (y 1) * Real.cos (y 2))) • eBasis 0 +
      (y 0 * (Real.sin (y 1) * Real.sin (y 2))) • eBasis 1 +
      (y 0 * Real.cos (y 1)) • eBasis 2 := by
    ext y k
    simp [sphMap, spherePt, smul_add, smul_smul]
  rw [heq]
  have hsum := ((ha0.smul_const (eBasis 0)).add (ha1.smul_const (eBasis 1))).add
    (ha2.smul_const (eBasis 2))
  refine hsum.congr_fderiv ?_
  ext w k
  simp [sphJac, spherePt, eBasis_inner, eBasis_apply]
  fin_cases k <;> simp <;> ring

private lemma sphJac_det (v : E3) : (sphJac v).det = v 0 ^ 2 * Real.sin (v 1) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix eBasis.toBasis, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix eBasis.toBasis eBasis.toBasis (sphJac v : E3 →ₗ[ℝ] E3) i j =
        (sphJac v (eBasis j)) i := by
    intro i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe, eBasis_inner]
  simp only [hentry]
  have h00 : (sphJac v (eBasis 0)) 0 = Real.sin (v 1) * Real.cos (v 2) := by
    simp [sphJac, spherePt, eBasis_apply]
  have h10 : (sphJac v (eBasis 0)) 1 = Real.sin (v 1) * Real.sin (v 2) := by
    simp [sphJac, spherePt, eBasis_apply]
  have h20 : (sphJac v (eBasis 0)) 2 = Real.cos (v 1) := by
    simp [sphJac, spherePt, eBasis_apply]
  have h01 : (sphJac v (eBasis 1)) 0 = v 0 * (Real.cos (v 1) * Real.cos (v 2)) := by
    simp [sphJac, eBasis_apply]
  have h11 : (sphJac v (eBasis 1)) 1 = v 0 * (Real.cos (v 1) * Real.sin (v 2)) := by
    simp [sphJac, eBasis_apply]
  have h21 : (sphJac v (eBasis 1)) 2 = v 0 * (-Real.sin (v 1)) := by
    simp [sphJac, eBasis_apply]
  have h02 : (sphJac v (eBasis 2)) 0 = v 0 * (-Real.sin (v 1) * Real.sin (v 2)) := by
    simp [sphJac, eBasis_apply]
  have h12 : (sphJac v (eBasis 2)) 1 = v 0 * (Real.sin (v 1) * Real.cos (v 2)) := by
    simp [sphJac, eBasis_apply]
  have h22 : (sphJac v (eBasis 2)) 2 = 0 := by
    simp [sphJac, eBasis_apply]
  rw [h00, h10, h20, h01, h11, h21, h02, h12, h22]
  have hc1 := Real.sin_sq_add_cos_sq (v 1)
  have hc2 := Real.cos_sq_add_sin_sq (v 2)
  have hfac : ∀ x : ℝ,
      x * (Real.sin (v 1) ^ 2 + Real.cos (v 1) ^ 2) * (Real.cos (v 2) ^ 2 + Real.sin (v 2) ^ 2) = x :=
    fun x => by rw [hc1, hc2, mul_one, mul_one]
  trans (v 0 ^ 2 * Real.sin (v 1) *
    (Real.sin (v 1) ^ 2 + Real.cos (v 1) ^ 2) * (Real.cos (v 2) ^ 2 + Real.sin (v 2) ^ 2))
  · ring
  · exact hfac _

private lemma sphMap_image_subset : sphMap '' B_box ⊆ ball (0 : E3) 1 := by
  rintro y ⟨v, hv, rfl⟩
  rw [mem_ball_zero_iff, sphMap, norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hv.1.1.le]
  exact hv.1.2

private lemma ball_diff_sphMap_image_subset :
    ball (0 : E3) 1 \ sphMap '' B_box ⊆ {y : E3 | y 1 = 0} := by
  intro y hy
  by_contra hy1
  apply hy.2
  have hy_ball : ‖y‖ < 1 := mem_ball_zero_iff.mp hy.1
  have hy_pos : 0 < ‖y‖ := by
    by_contra h0
    have hyn : ‖y‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg y)
    rw [norm_eq_zero] at hyn
    exact hy1 (by simp [hyn])
  let r : ℝ := ‖y‖
  let u : E3 := r⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  have hu1_ne : u 1 ≠ 0 := by
    simp only [u, PiLp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hy_pos.ne') hy1
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    rw [← norm_sq_E3, hu_norm, one_pow]
  have hu2_lt : |u 2| < 1 := by
    have h1 : 0 < u 1 ^ 2 := sq_pos_of_ne_zero hu1_ne
    have h0 : 0 ≤ u 0 ^ 2 := sq_nonneg _
    rw [abs_lt]
    constructor <;> nlinarith
  have hu2_mem : u 2 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hu2_lt
  let θ : ℝ := Real.arccos (u 2)
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hu2_mem.2
  have hθpi : θ < Real.pi := by
    have hle : θ ≤ Real.pi := Real.arccos_le_pi _
    refine lt_of_le_of_ne hle fun heq => ?_
    have hc : Real.cos θ = -1 := by rw [heq, Real.cos_pi]
    rw [Real.cos_arccos hu2_mem.1.le hu2_mem.2.le] at hc
    linarith [hu2_mem.1]
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hcosθ : Real.cos θ = u 2 := Real.cos_arccos hu2_mem.1.le hu2_mem.2.le
  have hsinθ_sq : Real.sin θ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    rw [hcosθ] at this
    linarith
  let a : ℝ := u 0 / Real.sin θ
  let b : ℝ := u 1 / Real.sin θ
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    rw [div_pow, div_pow, ← add_div, ← hsinθ_sq, div_self (sq_pos_of_pos hsinθ_pos).ne']
  have hb_ne : b ≠ 0 := div_ne_zero hu1_ne hsinθ_pos.ne'
  have ha_lt : |a| < 1 := by
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb_ne
    rw [abs_lt]
    constructor <;> nlinarith
  let ψ : ℝ := Real.arccos a
  have hψ_mem : ψ ∈ Set.Ioo 0 Real.pi := by
    refine ⟨Real.arccos_pos.mpr (abs_lt.mp ha_lt).2, lt_of_le_of_ne (Real.arccos_le_pi a) fun heq => ?_⟩
    have hc : Real.cos ψ = -1 := by rw [heq, Real.cos_pi]
    rw [Real.cos_arccos (abs_lt.mp ha_lt).1.le (abs_lt.mp ha_lt).2.le] at hc
    linarith [(abs_lt.mp ha_lt).1]
  have hcosψ : Real.cos ψ = a := Real.cos_arccos (abs_lt.mp ha_lt).1.le (abs_lt.mp ha_lt).2.le
  have hsinψ_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_mem.1 hψ_mem.2
  have hsinψ_sq : Real.sin ψ ^ 2 = b ^ 2 := by
    have := Real.sin_sq_add_cos_sq ψ
    rw [hcosψ] at this
    linarith
  let φ : ℝ := if 0 < b then ψ else 2 * Real.pi - ψ
  have hφ_mem : φ ∈ Set.Ioo 0 (2 * Real.pi) := by
    dsimp [φ]
    split_ifs
    · exact ⟨hψ_mem.1, by linarith [hψ_mem.2, Real.pi_pos]⟩
    · exact ⟨by linarith [hψ_mem.2], by linarith [hψ_mem.1]⟩
  have hcosφ : Real.cos φ = a := by
    dsimp [φ]
    split_ifs <;> simp [hcosψ, Real.cos_two_pi_sub]
  have hsinφ : Real.sin φ = b := by
    dsimp [φ]
    split_ifs with hb
    · have hsq : Real.sin ψ ^ 2 = b ^ 2 := hsinψ_sq
      nlinarith
    · have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hb_ne
      rw [Real.sin_two_pi_sub]
      nlinarith [hsinψ_sq]
  let v : E3 := WithLp.toLp 2 ![r, θ, φ]
  refine ⟨v, ⟨⟨hy_pos, hy_ball⟩, ⟨hθ0, hθpi⟩, hφ_mem⟩, ?_⟩
  ext i
  have hv0 : v 0 = r := rfl
  have hv1 : v 1 = θ := rfl
  have hv2 : v 2 = φ := rfl
  simp only [sphMap, PiLp.smul_apply, smul_eq_mul, hv0, hv1, hv2]
  have hr_eq : ∀ j : Fin 3, r * u j = y j := fun j => by
    simp only [u, PiLp.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
  fin_cases i
  · change r * (spherePt (θ, φ)) 0 = y 0
    rw [(spherePt_apply _).1, hcosφ]
    dsimp [a]
    rw [mul_div_cancel₀ _ hsinθ_pos.ne']
    exact hr_eq 0
  · change r * (spherePt (θ, φ)) 1 = y 1
    rw [(spherePt_apply _).2.1, hsinφ]
    dsimp [b]
    rw [mul_div_cancel₀ _ hsinθ_pos.ne']
    exact hr_eq 1
  · change r * (spherePt (θ, φ)) 2 = y 2
    rw [(spherePt_apply _).2.2, hcosθ]
    exact hr_eq 2

private lemma volume_hyperplane_zero : volume {y : E3 | y 1 = 0} = 0 := by
  let L : E3 →ₗ[ℝ] ℝ := ((innerSL ℝ (eBasis 1)) : E3 →ₗ[ℝ] ℝ)
  have hker : {y : E3 | y 1 = 0} = (LinearMap.ker L : Set E3) := by
    ext y
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, L,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, eBasis_inner]
  rw [hker]
  refine Measure.addHaar_submodule volume (LinearMap.ker L) ?_
  intro htop
  have hmem : eBasis 1 ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
  simp only [LinearMap.mem_ker, L, ContinuousLinearMap.coe_coe, innerSL_apply_apply, eBasis_inner,
    eBasis_apply, ↓reduceIte] at hmem
  norm_num at hmem

private lemma sphMap_image_ae_eq : (sphMap '' B_box : Set E3) =ᵐ[volume] ball (0 : E3) 1 := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨?_, measure_mono_null ball_diff_sphMap_image_subset volume_hyperplane_zero⟩
  rw [Set.sdiff_eq_empty.mpr sphMap_image_subset, measure_empty]

private lemma sphereAvg_eq_ball_integral (g : E3 → ℝ) (_hg : Continuous g) :
    ∫ y in ball (0 : E3) 1, g (‖y‖⁻¹ • y) = (4 * Real.pi / 3) * sphereAvg g := by
  rw [← setIntegral_congr_set sphMap_image_ae_eq]
  have hderiv : ∀ v ∈ B_box, HasFDerivWithinAt sphMap (sphJac v) B_box v :=
    fun v _ => (hasFDerivAt_sphMap v).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume B_box_open.measurableSet hderiv sphMap_injOn]
  have hcongr : Set.EqOn
      (fun v => |(sphJac v).det| • g (‖sphMap v‖⁻¹ • sphMap v))
      (fun v => (v 0) ^ 2 * (g (spherePt (v 1, v 2)) * Real.sin (v 1))) B_box := by
    intro v hv
    rcases hv with ⟨hv0, hv1, _⟩
    have hsin : 0 < Real.sin (v 1) := Real.sin_pos_of_pos_of_lt_pi hv1.1 hv1.2
    have hdet : |(sphJac v).det| = (v 0) ^ 2 * Real.sin (v 1) := by
      rw [sphJac_det, abs_of_pos (mul_pos (sq_pos_of_pos hv0.1) hsin)]
    have hunit : ‖sphMap v‖⁻¹ • sphMap v = spherePt (v 1, v 2) := by
      simp only [sphMap, norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hv0.1.le,
        smul_smul, inv_mul_cancel₀ hv0.1.ne', one_smul]
    dsimp only
    rw [smul_eq_mul, hdet, hunit]
    ring
  rw [setIntegral_congr_fun B_box_open.measurableSet hcongr]
  let S₃ : Set (ℝ × (ℝ × ℝ)) := Set.Ioo 0 1 ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))
  have hBpre : B_box = e3Prod ⁻¹' S₃ := by
    ext v
    rfl
  rw [hBpre]
  have hemb := e3Prod.measurableEmbedding
  have htrans := e3Prod_mp.setIntegral_preimage_emb hemb
    (fun p : ℝ × (ℝ × ℝ) => p.1 ^ 2 * (g (spherePt p.2) * Real.sin p.2.1)) S₃
  change ∫ x in e3Prod ⁻¹' S₃, (e3Prod x).1 ^ 2 * (g (spherePt (e3Prod x).2) * Real.sin (e3Prod x).2.1) = _
  rw [htrans]
  have hint_prod :
      ∫ p in S₃, p.1 ^ 2 * (g (spherePt p.2) * Real.sin p.2.1) =
        (∫ r in Set.Ioo (0 : ℝ) 1, r ^ 2) *
          (∫ q in Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi), g (spherePt q) * Real.sin q.1) := by
    have hvol₁ : (volume : Measure (ℝ × (ℝ × ℝ))).restrict S₃ =
        (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
      (Measure.prod_restrict _ _).symm
    dsimp [S₃] at hvol₁ ⊢
    rw [hvol₁, integral_prod_mul (f := fun r : ℝ => r ^ 2)
      (g := fun q : ℝ × ℝ => g (spherePt q) * Real.sin q.1)]
  rw [hint_prod]
  have hr : ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 2 = 1 / 3 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    norm_num
  have hq : ∫ q in Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi), g (spherePt q) * Real.sin q.1 =
      ∫ q, g (spherePt q) * Real.sin q.1 ∂μS := by
    have hvol₂ : (volume : Measure (ℝ × ℝ)).restrict
          (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) =
        (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod
          (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
      (Measure.prod_restrict _ _).symm
    rw [hvol₂]
    have h1 : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) = volume.restrict (Set.Icc 0 Real.pi) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    have h2 : (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) =
        volume.restrict (Set.Icc 0 (2 * Real.pi)) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    rw [h1, h2]
    rfl
  rw [hr, hq]
  dsimp [sphereAvg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma sphereAvg_comp_isometry (Q : E3 ≃ₗᵢ[ℝ] E3) (g : E3 → ℝ) (hg : Continuous g) :
    sphereAvg (g ∘ Q) = sphereAvg g := by
  have hcg : Continuous (g ∘ Q) := hg.comp Q.continuous
  have h1 := sphereAvg_eq_ball_integral (g ∘ Q) hcg
  have h2 := sphereAvg_eq_ball_integral g hg
  have hQ_ball : Q ⁻¹' ball (0 : E3) 1 = ball (0 : E3) 1 := by
    ext y
    simp only [Set.mem_preimage, mem_ball_zero_iff, Q.norm_map]
  have hQ_mp := Q.measurePreserving
  have hemb := Q.toMeasurableEquiv.measurableEmbedding
  have hmap : ∫ y in ball (0 : E3) 1, (g ∘ Q) (‖y‖⁻¹ • y) =
      ∫ y in ball (0 : E3) 1, g (‖y‖⁻¹ • y) := by
    conv_lhs => rw [← hQ_ball]
    have hf : (fun y : E3 => (g ∘ Q) (‖y‖⁻¹ • y)) = (fun z : E3 => g (‖z‖⁻¹ • z)) ∘ Q := by
      ext y
      simp only [Function.comp_apply, map_smul, Q.norm_map]
    rw [hf]
    exact hQ_mp.setIntegral_preimage_emb hemb (fun z : E3 => g (‖z‖⁻¹ • z)) (ball 0 1)
  have hpi : (4 * Real.pi / 3 : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  exact mul_left_cancel₀ hpi (h1.symm.trans (hmap.trans h2))

private lemma exists_isometry_map_e2 (u : E3) (hu : ‖u‖ = 1) :
    ∃ Q : E3 ≃ₗᵢ[ℝ] E3, Q (eBasis 2) = u := by
  by_cases heq : u = eBasis 2
  · exact ⟨LinearIsometryEquiv.refl ℝ E3, by simp [heq]⟩
  let w : E3 := u - eBasis 2
  have hw0 : w ≠ 0 := sub_ne_zero.mpr heq
  have hw_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw0)
  have he2_norm : ‖eBasis 2‖ = 1 := eBasis.orthonormal.norm_eq_one 2
  have hw_expand : ‖w‖ ^ 2 = 2 - 2 * inner ℝ u (eBasis 2) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hu, he2_norm, one_pow]
    rw [real_inner_comm (eBasis 2) u]
    ring
  have hwe2 : inner ℝ w (eBasis 2) = -(‖w‖ ^ 2 / 2) := by
    have : inner ℝ w (eBasis 2) = inner ℝ u (eBasis 2) - 1 := by
      simp [w, inner_sub_left, he2_norm]
    linarith
  let Qₗ : E3 →ₗ[ℝ] E3 :=
    LinearMap.id - (2 / ‖w‖ ^ 2) • (LinearMap.toSpanSingleton ℝ E3 w).comp (innerₛₗ ℝ w)
  have hQ_apply : ∀ v : E3, Qₗ v = v - (2 * inner ℝ w v / ‖w‖ ^ 2) • w := fun v => by
    simp [Qₗ, LinearMap.toSpanSingleton_apply, smul_smul]
    ring_nf
  have hQ_norm : ∀ v : E3, ‖Qₗ v‖ = ‖v‖ := fun v => by
    have hsq : ‖Qₗ v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [hQ_apply, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
      rw [real_inner_comm v w]
      field_simp [hw_sq.ne']
      ring
    nlinarith [norm_nonneg (Qₗ v), norm_nonneg v]
  have hQ_invol : ∀ v : E3, Qₗ (Qₗ v) = v := fun v => by
    have hin : inner ℝ w (Qₗ v) = -inner ℝ w v := by
      rw [hQ_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hw_sq.ne']
      ring
    rw [hQ_apply, hin, hQ_apply]
    have hneg : 2 * -inner ℝ w v / ‖w‖ ^ 2 = -(2 * inner ℝ w v / ‖w‖ ^ 2) := by ring
    rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  let Q : E3 ≃ₗᵢ[ℝ] E3 :=
    { toLinearEquiv :=
        { toFun := Qₗ
          invFun := Qₗ
          left_inv := hQ_invol
          right_inv := hQ_invol
          map_add' := Qₗ.map_add
          map_smul' := Qₗ.map_smul }
      norm_map' := hQ_norm }
  refine ⟨Q, ?_⟩
  change Qₗ (eBasis 2) = u
  rw [hQ_apply, hwe2]
  have hc : 2 * -(‖w‖ ^ 2 / 2) / ‖w‖ ^ 2 = -1 := by
    field_simp [hw_sq.ne']
  rw [hc, neg_one_smul, sub_neg_eq_add]
  dsimp [w]
  exact add_sub_cancel _ _

/-! ### Part 3: 3D Poisson Kernel, Integrability & Harmonicity of Poisson Integral -/

private noncomputable def pk3 (r : ℝ) (y z : E3) : ℝ :=
  r * (r ^ 2 - ‖y‖ ^ 2) * (‖y - z‖ ^ 2) ^ (-(3 / 2 : ℝ))

private lemma pk3_eq_div (r : ℝ) (y z : E3) (hyz : y ≠ z) :
    pk3 r y z = r * (r ^ 2 - ‖y‖ ^ 2) / ‖y - z‖ ^ 3 := by
  dsimp [pk3]
  have hn : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
  have hpow : (‖y - z‖ ^ 2) ^ (-(3 / 2 : ℝ)) = (‖y - z‖ ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast ‖y - z‖ 2, ← Real.rpow_mul hn.le]
    have h2 : ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_neg hn.le, Real.rpow_natCast]
  rw [hpow, div_eq_mul_inv]

private lemma pk3_nonneg {r : ℝ} (hr : 0 < r) {y z : E3} (hy : y ∈ ball (0 : E3) r) :
    0 ≤ pk3 r y z := by
  have hy_lt : ‖y‖ < r := mem_ball_zero_iff.mp hy
  have hnum : 0 ≤ r * (r ^ 2 - ‖y‖ ^ 2) := mul_nonneg hr.le (by nlinarith [norm_nonneg y])
  exact mul_nonneg hnum (Real.rpow_nonneg (sq_nonneg _) _)

private lemma sphereAvg_pk3_zero (r : ℝ) (hr : 0 < r) :
    sphereAvg (fun ω => pk3 r 0 (r • ω)) = 1 := by
  have hcon : sphereAvg (fun ω => pk3 r 0 (r • ω)) = sphereAvg (fun _ => (1 : ℝ)) := by
    dsimp [sphereAvg]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hn : ‖(0 : E3) - r • spherePt p‖ = r := by
      rw [zero_sub, norm_neg, norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hr.le]
    have hne : (0 : E3) ≠ r • spherePt p := by
      intro h0
      have := congrArg norm h0
      rw [norm_zero, norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hr.le] at this
      exact hr.ne this
    rw [pk3_eq_div r 0 (r • spherePt p) hne, norm_zero, zero_pow two_ne_zero, sub_zero, hn]
    have : r * r ^ 2 / r ^ 3 = 1 := by field_simp [hr.ne']
    rw [this]
  rw [hcon, sphereAvg_const]

private lemma sphereAvg_pk3 (r : ℝ) (hr : 0 < r) (y : E3) (hy : y ∈ ball (0 : E3) r) :
    sphereAvg (fun ω => pk3 r y (r • ω)) = 1 := by
  by_cases hy0 : y = 0
  · subst hy0; exact sphereAvg_pk3_zero r hr
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hy_lt : ‖y‖ < r := mem_ball_zero_iff.mp hy
  let ρ : ℝ := ‖y‖
  let d : ℝ := r - ρ
  have hd : 0 < d := sub_pos.mpr hy_lt
  let g_reg : E3 → ℝ := fun ω =>
    r * (r ^ 2 - ρ ^ 2) * (max (‖y - r • ω‖ ^ 2) (d ^ 2)) ^ (-(3 / 2 : ℝ))
  have hg_cont : Continuous g_reg := by
    refine Continuous.mul continuous_const (Continuous.rpow_const (by fun_prop) fun ω => Or.inl ?_)
    exact (lt_max_of_lt_right (sq_pos_of_pos hd)).ne'
  have hg_eq_unit : ∀ ω : E3, ‖ω‖ = 1 → g_reg ω = pk3 r y (r • ω) := fun ω hω => by
    have htri : d ≤ ‖y - r • ω‖ := by
      have h1 : ‖r • ω‖ = r := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr.le]
      have hrev : ‖r • ω‖ - ‖y‖ ≤ ‖r • ω - y‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev, h1] at hrev
      exact hrev
    have hsq : d ^ 2 ≤ ‖y - r • ω‖ ^ 2 := by nlinarith
    dsimp [g_reg, pk3]
    rw [max_eq_left hsq]
  let u : E3 := ρ⁻¹ • y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  obtain ⟨Q, hQ⟩ := exists_isometry_map_e2 u hu
  have hQy : Q (ρ • eBasis 2) = y := by
    rw [map_smul, hQ]
    simp [u, ρ, smul_smul, mul_inv_cancel₀ hy_pos.ne']
  have hrot : sphereAvg (fun ω => pk3 r y (r • ω)) =
      sphereAvg (fun ω => pk3 r (ρ • eBasis 2) (r • ω)) := by
    have havg1 : sphereAvg (fun ω => pk3 r y (r • ω)) = sphereAvg g_reg := by
      dsimp [sphereAvg]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      rw [hg_eq_unit (spherePt p) (norm_spherePt p)]
    have havg2 : sphereAvg (g_reg ∘ Q) = sphereAvg (fun ω => pk3 r (ρ • eBasis 2) (r • ω)) := by
      dsimp [sphereAvg]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      rw [hg_eq_unit (Q (spherePt p)) (by rw [Q.norm_map, norm_spherePt])]
      dsimp [pk3]
      have hnorm : ‖y‖ = ‖ρ • eBasis 2‖ := by
        rw [norm_smul, Real.norm_of_nonneg hy_pos.le, eBasis.orthonormal.norm_eq_one 2, mul_one]
      have hdiff : ‖y - r • Q (spherePt p)‖ = ‖ρ • eBasis 2 - r • spherePt p‖ := by
        rw [← hQy, ← map_smul Q r (spherePt p), ← map_sub, Q.norm_map]
      rw [hnorm, hdiff]
    rw [havg1, ← sphereAvg_comp_isometry Q g_reg hg_cont, havg2]
  rw [hrot]
  have hdist_std : ∀ p : ℝ × ℝ, ‖ρ • eBasis 2 - r • spherePt p‖ ^ 2 =
      r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.cos p.1 := fun p => by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, eBasis.orthonormal.norm_eq_one, norm_spherePt, one_pow, mul_one,
      starRingEnd_apply, star_trivial]
    rw [real_inner_comm (eBasis 2) (spherePt p), eBasis_inner, (spherePt_apply p).2.2]
    ring
  have hnorm_std : ‖ρ • eBasis 2‖ ^ 2 = ρ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hy_pos.le, eBasis.orthonormal.norm_eq_one 2, mul_one]
  dsimp [sphereAvg, μS]
  have hfun : (fun p : ℝ × ℝ => pk3 r (ρ • eBasis 2) (r • spherePt p) * Real.sin p.1) =
      fun p => (r * (r ^ 2 - ρ ^ 2) * (r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.cos p.1) ^ (-(3 / 2 : ℝ)) *
        Real.sin p.1) * (1 : ℝ) := by
    ext p
    dsimp [pk3]
    rw [hnorm_std, hdist_std p]
    ring
  rw [hfun]
  have hint_prod := integral_prod_mul (μ := volume.restrict (Set.Icc (0 : ℝ) Real.pi))
    (ν := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (fun θ => r * (r ^ 2 - ρ ^ 2) * (r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.cos θ) ^ (-(3 / 2 : ℝ)) * Real.sin θ)
    (fun _ => (1 : ℝ))
  rw [hint_prod]
  have hphi : ∫ _ in Set.Icc (0 : ℝ) (2 * Real.pi), (1 : ℝ) = 2 * Real.pi := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
    simp
  have hθ_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, 0 < r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.cos θ := fun θ _ => by
    have hc : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have h1 : 2 * r * ρ * Real.cos θ ≤ 2 * r * ρ := by
      have : 0 ≤ 2 * r * ρ := by positivity
      nlinarith
    nlinarith [sub_pos.mpr hy_lt]
  let G : ℝ → ℝ := fun θ =>
    -((r ^ 2 - ρ ^ 2) / ρ) * (r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.cos θ) ^ (-(1 / 2 : ℝ))
  have hG_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt G (r * (r ^ 2 - ρ ^ 2) * (r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.cos θ) ^ (-(3 / 2 : ℝ)) *
        Real.sin θ) θ := fun θ hθ => by
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hpos_val := hθ_pos θ hθ
    have hbase : HasDerivAt (fun t => r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.cos t)
        (2 * r * ρ * Real.sin θ) θ := by
      have h1 := ((Real.hasDerivAt_cos θ).const_mul (2 * r * ρ)).const_sub (r ^ 2 + ρ ^ 2)
      exact h1.congr_deriv (by ring)
    have hrpow := hbase.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos_val.ne')
    have htot := hrpow.const_mul (-((r ^ 2 - ρ ^ 2) / ρ))
    exact htot.congr_deriv (by
      have hρ : ρ ≠ 0 := hy_pos.ne'
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
      field_simp [hρ])
  have hθ_int : IntervalIntegrable
      (fun θ => r * (r ^ 2 - ρ ^ 2) * (r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.cos θ) ^ (-(3 / 2 : ℝ)) *
        Real.sin θ) volume 0 Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le Real.pi_pos.le]
    refine ((ContinuousOn.mul continuousOn_const ?_).mul Real.continuous_sin.continuousOn)
    refine ContinuousOn.rpow_const ?_ fun θ hθ => Or.inl (hθ_pos θ hθ).ne'
    fun_prop
  have hθ_val : ∫ θ in Set.Icc (0 : ℝ) Real.pi,
      r * (r ^ 2 - ρ ^ 2) * (r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.cos θ) ^ (-(3 / 2 : ℝ)) * Real.sin θ = 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hθ_int]
    dsimp [G]
    rw [Real.cos_pi, Real.cos_zero]
    have hpi_base : r ^ 2 + ρ ^ 2 - 2 * r * ρ * -1 = (r + ρ) ^ 2 := by ring
    have h0_base : r ^ 2 + ρ ^ 2 - 2 * r * ρ * 1 = (r - ρ) ^ 2 := by ring
    have hpow_add : ((r + ρ) ^ 2) ^ (-(1 / 2 : ℝ)) = (r + ρ)⁻¹ := by
      have hp : 0 < r + ρ := by linarith
      rw [← Real.rpow_natCast (r + ρ) 2, ← Real.rpow_mul hp.le]
      norm_num
      exact Real.rpow_neg_one (r + ρ)
    have hpow_sub : ((r - ρ) ^ 2) ^ (-(1 / 2 : ℝ)) = (r - ρ)⁻¹ := by
      rw [← Real.rpow_natCast (r - ρ) 2, ← Real.rpow_mul hd.le]
      norm_num
      exact Real.rpow_neg_one (r - ρ)
    rw [hpi_base, h0_base, hpow_add, hpow_sub]
    have h1 : r + ρ ≠ 0 := by linarith
    have h2 : r - ρ ≠ 0 := hd.ne'
    have hρ : ρ ≠ 0 := hy_pos.ne'
    field_simp [hρ, h1, h2]
    ring
  rw [hθ_val, hphi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private noncomputable def PK1 (r : ℝ) (y z : E3) : E3 →L[ℝ] ℝ :=
  (-2 * r * (‖y - z‖ ^ 2) ^ (-(3 / 2 : ℝ))) • innerSL ℝ y +
    (-3 * r * (r ^ 2 - ‖y‖ ^ 2) * (‖y - z‖ ^ 2) ^ (-(5 / 2 : ℝ))) • innerSL ℝ (y - z)

private noncomputable def innerCLM : E3 →L[ℝ] (E3 →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x => innerSL ℝ x
      map_add' := fun x y => by ext v; simp
      map_smul' := fun c x => by ext v; simp }
    1 (fun x => by simp [innerSL_apply_norm])

private lemma innerCLM_apply (x v : E3) : innerCLM x v = inner ℝ x v := rfl

private noncomputable def PK2 (r : ℝ) (y z : E3) : E3 →L[ℝ] (E3 →L[ℝ] ℝ) :=
  let s : ℝ := ‖y - z‖ ^ 2
  let A : ℝ := r ^ 2 - ‖y‖ ^ 2
  let c1 : ℝ := -2 * r * s ^ (-(3 / 2 : ℝ))
  let c1' : E3 →L[ℝ] ℝ := (6 * r * s ^ (-(5 / 2 : ℝ))) • innerSL ℝ (y - z)
  let c2 : ℝ := -3 * r * A * s ^ (-(5 / 2 : ℝ))
  let c2' : E3 →L[ℝ] ℝ := (6 * r * s ^ (-(5 / 2 : ℝ))) • innerSL ℝ y +
    (15 * r * A * s ^ (-(7 / 2 : ℝ))) • innerSL ℝ (y - z)
  (c1 • innerCLM + c1'.smulRight (innerSL ℝ y)) +
    (c2 • innerCLM + c2'.smulRight (innerSL ℝ (y - z)))

private lemma hasFDerivAt_pk3 (r : ℝ) {y z : E3} (hyz : y ≠ z) :
    HasFDerivAt (fun x => pk3 r x z) (PK1 r y z) y := by
  have hs_pos : 0 < ‖y - z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyz))
  have hnorm_sq : HasFDerivAt (fun x : E3 => ‖x‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hA : HasFDerivAt (fun x : E3 => r * (r ^ 2 - ‖x‖ ^ 2)) ((-2 * r) • innerSL ℝ y) y := by
    have h1 := ((hnorm_sq.const_sub (r ^ 2)).const_mul r)
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, neg_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hdiff : HasFDerivAt (fun x : E3 => x - z) (ContinuousLinearMap.id ℝ E3) y :=
    (hasFDerivAt_id y).sub_const z
  have hdiff_sq : HasFDerivAt (fun x : E3 => ‖x - z‖ ^ 2) (2 • innerSL ℝ (y - z)) y := by
    have h1 := (hasStrictFDerivAt_norm_sq (y - z)).hasFDerivAt.comp y hdiff
    refine h1.congr_fderiv ?_
    ext v
    simp
  have hs_pow : HasFDerivAt (fun x : E3 => (‖x - z‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      ((-3 * (‖y - z‖ ^ 2) ^ (-(5 / 2 : ℝ))) • innerSL ℝ (y - z)) y := by
    have hr := hdiff_sq.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hs_pos.ne')
    refine hr.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_num [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]
    ring
  have hprod := hA.mul hs_pow
  change HasFDerivAt (fun x => pk3 r x z) (PK1 r y z) y
  refine hprod.congr_fderiv ?_
  ext v
  simp only [PK1, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_PK1 (r : ℝ) {y z : E3} (hyz : y ≠ z) :
    HasFDerivAt (fun x => PK1 r x z) (PK2 r y z) y := by
  have hs_pos : 0 < ‖y - z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyz))
  have hnorm_sq : HasFDerivAt (fun x : E3 => ‖x‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hdiff : HasFDerivAt (fun x : E3 => x - z) (ContinuousLinearMap.id ℝ E3) y :=
    (hasFDerivAt_id y).sub_const z
  have hdiff_sq : HasFDerivAt (fun x : E3 => ‖x - z‖ ^ 2) (2 • innerSL ℝ (y - z)) y := by
    have h1 := (hasStrictFDerivAt_norm_sq (y - z)).hasFDerivAt.comp y hdiff
    refine h1.congr_fderiv ?_
    ext v; simp
  have hc1_deriv : HasFDerivAt (fun x : E3 => -2 * r * (‖x - z‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      ((6 * r * (‖y - z‖ ^ 2) ^ (-(5 / 2 : ℝ))) • innerSL ℝ (y - z)) y := by
    have hr := (hdiff_sq.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hs_pos.ne')).const_mul (-2 * r)
    refine hr.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]
    ring
  have hc2_deriv : HasFDerivAt
      (fun x : E3 => -3 * r * (r ^ 2 - ‖x‖ ^ 2) * (‖x - z‖ ^ 2) ^ (-(5 / 2 : ℝ)))
      ((6 * r * (‖y - z‖ ^ 2) ^ (-(5 / 2 : ℝ))) • innerSL ℝ y +
        (15 * r * (r ^ 2 - ‖y‖ ^ 2) * (‖y - z‖ ^ 2) ^ (-(7 / 2 : ℝ))) • innerSL ℝ (y - z)) y := by
    have hA : HasFDerivAt (fun x : E3 => -3 * r * (r ^ 2 - ‖x‖ ^ 2)) ((6 * r) • innerSL ℝ y) y := by
      refine ((hnorm_sq.const_sub (r ^ 2)).const_mul (-3 * r)).congr_fderiv ?_
      ext v
      simp only [smul_apply, neg_apply, smul_eq_mul, nsmul_eq_mul]
      ring
    have hr5 : HasFDerivAt (fun x : E3 => (‖x - z‖ ^ 2) ^ (-(5 / 2 : ℝ)))
        ((-5 * (‖y - z‖ ^ 2) ^ (-(7 / 2 : ℝ))) • innerSL ℝ (y - z)) y := by
      refine (hdiff_sq.rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hs_pos.ne')).congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
      rw [show -(5 / 2 : ℝ) - 1 = -(7 / 2 : ℝ) by norm_num]
      ring
    refine (hA.mul hr5).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hL1 : HasFDerivAt (fun x : E3 => (innerSL ℝ x : E3 →L[ℝ] ℝ)) innerCLM y :=
    innerCLM.hasFDerivAt
  have hL2 : HasFDerivAt (fun x : E3 => (innerSL ℝ (x - z) : E3 →L[ℝ] ℝ)) innerCLM y := by
    have h1 := innerCLM.hasFDerivAt.comp y hdiff
    refine h1.congr_fderiv ?_
    ext u v; simp
  have ht1 := hc1_deriv.smul hL1
  have ht2 := hc2_deriv.smul hL2
  refine (ht1.add ht2).congr_fderiv ?_
  ext u v
  dsimp [PK2]

private lemma trace_PK2_eq_zero (r : ℝ) {y z : E3} (hz : ‖z‖ = r) (hyz : y ≠ z) :
    ∑ i : Fin 3, PK2 r y z (eBasis i) (eBasis i) = 0 := by
  let s : ℝ := ‖y - z‖ ^ 2
  have hs_pos : 0 < s := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyz))
  have hsum_e : ∀ a b : E3, ∑ i : Fin 3, inner ℝ a (eBasis i) * inner ℝ b (eBasis i) = inner ℝ a b := by
    intro a b
    rw [Fin.sum_univ_three]
    simp only [real_inner_comm (eBasis _) _, eBasis_inner]
    rw [inner_E3]
  have hsum1 : ∑ i : Fin 3, inner ℝ (eBasis i) (eBasis i) = (3 : ℝ) := by
    simp [eBasis.orthonormal.norm_eq_one]
  have hsum_yd : ∑ i : Fin 3, inner ℝ (y - z) (eBasis i) * inner ℝ y (eBasis i) = inner ℝ y (y - z) := by
    rw [hsum_e, real_inner_comm]
  have hsum_dy : ∑ i : Fin 3, inner ℝ y (eBasis i) * inner ℝ (y - z) (eBasis i) = inner ℝ y (y - z) :=
    hsum_e y (y - z)
  have hsum_dd : ∑ i : Fin 3, inner ℝ (y - z) (eBasis i) * inner ℝ (y - z) (eBasis i) = s := by
    rw [hsum_e, real_inner_self_eq_norm_sq]
  have hsum_eq : ∑ i : Fin 3, PK2 r y z (eBasis i) (eBasis i) =
      r * (-6 * s ^ (-(3 / 2 : ℝ)) + (12 * inner ℝ y (y - z) - 9 * (r ^ 2 - ‖y‖ ^ 2)) *
        s ^ (-(5 / 2 : ℝ)) + 15 * (r ^ 2 - ‖y‖ ^ 2) * s * s ^ (-(7 / 2 : ℝ))) := by
    dsimp [PK2, s]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerCLM_apply,
      innerSL_apply_apply, smul_eq_mul, add_mul, mul_add, Finset.sum_add_distrib]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp only [hsum1, hsum_yd, hsum_dy, hsum_dd]
    dsimp [s]
    ring
  rw [hsum_eq]
  have hs35 : s ^ (-(3 / 2 : ℝ)) = s * s ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' hs_pos.le (by norm_num : (1 : ℝ) + -(5 / 2 : ℝ) ≠ 0)]
    norm_num
  have hs57 : s * s ^ (-(7 / 2 : ℝ)) = s ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' hs_pos.le (by norm_num : (1 : ℝ) + -(7 / 2 : ℝ) ≠ 0)]
    norm_num
  have hs_id : s = ‖y‖ ^ 2 - 2 * inner ℝ y z + r ^ 2 := by
    dsimp [s]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hz, real_inner_comm z y]
    ring
  have hyd_id : inner ℝ y (y - z) = ‖y‖ ^ 2 - inner ℝ y z := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  rw [show 15 * (r ^ 2 - ‖y‖ ^ 2) * s * s ^ (-(7 / 2 : ℝ)) =
      15 * (r ^ 2 - ‖y‖ ^ 2) * (s * s ^ (-(7 / 2 : ℝ))) by ring, hs35, hs57, hs_id, hyd_id]
  ring

private noncomputable def poissonIntegral (r : ℝ) (W : E3 → ℝ) (y : E3) : ℝ :=
  sphereAvg (fun ω => pk3 r y (r • ω) * W (r • ω))

private abbrev NormedContinuousOn {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    (f : X → F) (s : Set X) : Prop := ContinuousOn f s

private lemma normed_continuousOn_const {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    {s : Set X} (c : F) : NormedContinuousOn (fun _ : X => c) s := continuousOn_const

private lemma normed_continuousOn_add {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    {s : Set X} {f g : X → F} (hf : NormedContinuousOn f s) (hg : NormedContinuousOn g s) :
    NormedContinuousOn (fun x => f x + g x) s := hf.add hg

private lemma normed_continuousOn_smul {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set X} {c : X → ℝ} {f : X → F}
    (hc : ContinuousOn c s) (hf : NormedContinuousOn f s) :
    NormedContinuousOn (fun x => c x • f x) s := hc.smul hf

private lemma normed_continuousOn_comp {X Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup F] {s : Set X} {t : Set Y} {g : Y → F} {f : X → Y}
    (hg : NormedContinuousOn g t) (hf : ContinuousOn f s) (hst : Set.MapsTo f s t) :
    NormedContinuousOn (g ∘ f) s := hg.comp hf hst

private lemma normed_continuousOn_norm {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    {s : Set X} {f : X → F} (hf : NormedContinuousOn f s) :
    ContinuousOn (fun x => ‖f x‖) s := hf.norm

private abbrev NormedIntegrable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    (f : α → F) (μ : Measure α) : Prop := Integrable f μ

private lemma normed_integrableOn_compact {X F : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup F]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {K : Set X} {f : X → F} (hK : IsCompact K) (hf : NormedContinuousOn f K) :
    NormedIntegrable f (μ.restrict K) :=
  ContinuousOn.integrableOn_compact hK hf

private lemma normed_integrable_apply {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : α → E →L[ℝ] F} (hφ : NormedIntegrable φ μ) (v : E) :
    NormedIntegrable (fun a => φ a v) μ :=
  (ContinuousLinearMap.apply ℝ F v).integrable_comp hφ

private lemma normed_continuousOn_of_dominated {X α G : Type*} [TopologicalSpace X]
    [FirstCountableTopology X]
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {F : X → α → G} {bound : α → ℝ} {s : Set X}
    (hF_meas : ∀ x ∈ s, AEStronglyMeasurable (F x) μ)
    (h_bound : ∀ x ∈ s, ∀ᵐ a ∂μ, ‖F x a‖ ≤ bound a) (bound_integrable : Integrable bound μ)
    (h_cont : ∀ᵐ a ∂μ, NormedContinuousOn (fun x => F x a) s) :
    NormedContinuousOn (fun x => ∫ a, F x a ∂μ) s :=
  MeasureTheory.continuousOn_of_dominated hF_meas h_bound bound_integrable h_cont

private lemma contDiffAt_zero_of_normedContinuousOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} {x : E} (hf : NormedContinuousOn f s) (hs : s ∈ 𝓝 x) :
    ContDiffAt ℝ 0 f x := by
  rw [contDiffAt_zero]
  exact ⟨s, hs, hf⟩

private lemma innerSL_normed_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    {g : X → E3} (hg : ContinuousOn g s) :
    NormedContinuousOn (fun q => innerSL ℝ (g q)) s := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hg x hx) ε hε] with y hy
  have hsub : innerSL ℝ (g y) - innerSL ℝ (g x) = innerSL ℝ (g y - g x) :=
    (innerCLM.map_sub (g y) (g x)).symm
  rw [dist_eq_norm, hsub, innerSL_apply_norm]
  simpa [dist_eq_norm] using hy

private lemma continuousOn_smulRight_normed {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → (E3 →L[ℝ] ℝ)}
    (hf : NormedContinuousOn f s) (hg : NormedContinuousOn g s) :
    NormedContinuousOn (fun x => (f x).smulRight (g x)) s := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hnorm_sr : ∀ (a b : E3 →L[ℝ] ℝ), ‖a.smulRight b‖ ≤ ‖a‖ * ‖b‖ := fun a b =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖a u‖ * ‖b‖ ≤ (‖a‖ * ‖u‖) * ‖b‖ :=
            mul_le_mul_of_nonneg_right (a.le_opNorm u) (norm_nonneg b)
        _ = (‖a‖ * ‖b‖) * ‖u‖ := by ring
  let M : ℝ := ‖g x‖ + ‖f x‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := by positivity
  have hf' := Metric.tendsto_nhds.mp (hf x hx) (min δ 1) (lt_min hδ zero_lt_one)
  have hg' := Metric.tendsto_nhds.mp (hg x hx) (min δ 1) (lt_min hδ zero_lt_one)
  filter_upwards [hf', hg'] with y hy1 hy2
  have h1 : ‖f y - f x‖ < min δ 1 := by simpa [dist_eq_norm] using hy1
  have h2 : ‖g y - g x‖ < min δ 1 := by simpa [dist_eq_norm] using hy2
  have hfy_le : ‖f y‖ ≤ ‖f x‖ + 1 := by
    calc ‖f y‖ = ‖f x + (f y - f x)‖ := by rw [add_sub_cancel]
      _ ≤ ‖f x‖ + ‖f y - f x‖ := norm_add_le _ _
      _ ≤ ‖f x‖ + 1 := by linarith [h1.trans_le (min_le_right _ _)]
  have hsub : (f y).smulRight (g y) - (f x).smulRight (g x) =
      (f y - f x).smulRight (g x) + (f y).smulRight (g y - g x) := by
    ext u v
    simp [sub_smul, smul_sub]
  rw [dist_eq_norm, hsub]
  calc ‖(f y - f x).smulRight (g x) + (f y).smulRight (g y - g x)‖
      ≤ ‖(f y - f x).smulRight (g x)‖ + ‖(f y).smulRight (g y - g x)‖ :=
        norm_add_le ((f y - f x).smulRight (g x)) ((f y).smulRight (g y - g x))
    _ ≤ ‖f y - f x‖ * ‖g x‖ + ‖f y‖ * ‖g y - g x‖ :=
        add_le_add (hnorm_sr _ _) (hnorm_sr _ _)
    _ ≤ δ * ‖g x‖ + (‖f x‖ + 1) * δ := by
        gcongr
        · exact (h1.trans_le (min_le_left _ _)).le
        · exact (h2.trans_le (min_le_left _ _)).le
    _ = δ * M := by dsimp [M]; ring
    _ = ε / 2 := by dsimp [δ]; field_simp
    _ < ε := by linarith

private lemma PK0_continuousOn_K {r : ℝ} (W : E3 → ℝ)
    (hwt_cont : Continuous (fun p : ℝ × ℝ => W (r • spherePt p) * Real.sin p.1))
    (y₀ : E3) {δ : ℝ}
    (hnorm_pos : ∀ q ∈ (closedBall y₀ δ ×ˢ (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))),
      ‖q.1 - r • spherePt q.2‖ ^ 2 ≠ 0) :
    ContinuousOn (fun q : E3 × (ℝ × ℝ) =>
        (W (r • spherePt q.2) * Real.sin q.2.1) * pk3 r q.1 (r • spherePt q.2))
      (closedBall y₀ δ ×ˢ (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))) := by
  have hdiff : Continuous (fun q : E3 × (ℝ × ℝ) => q.1 - r • spherePt q.2) :=
    continuous_fst.sub (continuous_spherePt.const_smul r |>.comp continuous_snd)
  have hA : Continuous (fun q : E3 × (ℝ × ℝ) => r * (r ^ 2 - ‖q.1‖ ^ 2)) :=
    continuous_const.mul (continuous_const.sub (continuous_fst.norm.pow 2))
  have hs : ContinuousOn (fun q : E3 × (ℝ × ℝ) => (‖q.1 - r • spherePt q.2‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      (closedBall y₀ δ ×ˢ (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))) :=
    (hdiff.norm.pow 2).continuousOn.rpow_const fun q hq => Or.inl (hnorm_pos q hq)
  dsimp [pk3]
  exact (hwt_cont.comp continuous_snd).continuousOn.mul (hA.continuousOn.mul hs)

private lemma PK1_continuousOn_K {r : ℝ} (W : E3 → ℝ)
    (hwt_cont : Continuous (fun p : ℝ × ℝ => W (r • spherePt p) * Real.sin p.1))
    (y₀ : E3) {δ : ℝ}
    (hnorm_pos : ∀ q ∈ (closedBall y₀ δ ×ˢ (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))),
      ‖q.1 - r • spherePt q.2‖ ^ 2 ≠ 0) :
    ContinuousOn (fun q : E3 × (ℝ × ℝ) =>
        (W (r • spherePt q.2) * Real.sin q.2.1) • PK1 r q.1 (r • spherePt q.2))
      (closedBall y₀ δ ×ˢ (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))) := by
  let K := closedBall y₀ δ ×ˢ (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
  have hdiff : Continuous (fun q : E3 × (ℝ × ℝ) => q.1 - r • spherePt q.2) :=
    continuous_fst.sub (continuous_spherePt.const_smul r |>.comp continuous_snd)
  have hs3 : ContinuousOn (fun q : E3 × (ℝ × ℝ) => (‖q.1 - r • spherePt q.2‖ ^ 2) ^ (-(3 / 2 : ℝ))) K :=
    (hdiff.norm.pow 2).continuousOn.rpow_const fun q hq => Or.inl (hnorm_pos q hq)
  have hs5 : ContinuousOn (fun q : E3 × (ℝ × ℝ) => (‖q.1 - r • spherePt q.2‖ ^ 2) ^ (-(5 / 2 : ℝ))) K :=
    (hdiff.norm.pow 2).continuousOn.rpow_const fun q hq => Or.inl (hnorm_pos q hq)
  have hA : Continuous (fun q : E3 × (ℝ × ℝ) => -3 * r * (r ^ 2 - ‖q.1‖ ^ 2)) :=
    continuous_const.mul (continuous_const.sub (continuous_fst.norm.pow 2))
  have hiy : ContinuousOn (fun q : E3 × (ℝ × ℝ) => innerSL ℝ q.1) K :=
    (innerCLM.continuous.comp continuous_fst).continuousOn
  have hid : ContinuousOn (fun q : E3 × (ℝ × ℝ) => innerSL ℝ (q.1 - r • spherePt q.2)) K :=
    (innerCLM.continuous.comp hdiff).continuousOn
  refine ContinuousOn.smul (hwt_cont.comp continuous_snd).continuousOn ?_
  dsimp [PK1]
  exact ((continuousOn_const.mul hs3).smul hiy).add ((hA.continuousOn.mul hs5).smul hid)

private lemma PK2_continuousOn_K {r : ℝ} (W : E3 → ℝ)
    (hwt_cont : Continuous (fun p : ℝ × ℝ => W (r • spherePt p) * Real.sin p.1))
    (y₀ : E3) {δ : ℝ}
    (hnorm_pos : ∀ q ∈ (closedBall y₀ δ ×ˢ (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))),
      ‖q.1 - r • spherePt q.2‖ ^ 2 ≠ 0) :
    NormedContinuousOn
      (fun q : E3 × (ℝ × ℝ) =>
        (W (r • spherePt q.2) * Real.sin q.2.1) • PK2 r q.1 (r • spherePt q.2))
      (closedBall y₀ δ ×ˢ (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))) := by
  let K := closedBall y₀ δ ×ˢ (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
  have hdiff : Continuous (fun q : E3 × (ℝ × ℝ) => q.1 - r • spherePt q.2) :=
    continuous_fst.sub (continuous_spherePt.const_smul r |>.comp continuous_snd)
  have hs3 : ContinuousOn (fun q : E3 × (ℝ × ℝ) => (‖q.1 - r • spherePt q.2‖ ^ 2) ^ (-(3 / 2 : ℝ))) K :=
    (hdiff.norm.pow 2).continuousOn.rpow_const fun q hq => Or.inl (hnorm_pos q hq)
  have hs5 : ContinuousOn (fun q : E3 × (ℝ × ℝ) => (‖q.1 - r • spherePt q.2‖ ^ 2) ^ (-(5 / 2 : ℝ))) K :=
    (hdiff.norm.pow 2).continuousOn.rpow_const fun q hq => Or.inl (hnorm_pos q hq)
  have hs7 : ContinuousOn (fun q : E3 × (ℝ × ℝ) => (‖q.1 - r • spherePt q.2‖ ^ 2) ^ (-(7 / 2 : ℝ))) K :=
    (hdiff.norm.pow 2).continuousOn.rpow_const fun q hq => Or.inl (hnorm_pos q hq)
  have hA : ContinuousOn (fun q : E3 × (ℝ × ℝ) => r ^ 2 - ‖q.1‖ ^ 2) K :=
    (continuous_const.sub (continuous_fst.norm.pow 2)).continuousOn
  have hiy : NormedContinuousOn (fun q : E3 × (ℝ × ℝ) => innerSL ℝ q.1) K :=
    innerSL_normed_continuousOn continuous_fst.continuousOn
  have hid : NormedContinuousOn (fun q : E3 × (ℝ × ℝ) => innerSL ℝ (q.1 - r • spherePt q.2)) K :=
    innerSL_normed_continuousOn hdiff.continuousOn
  have hiy2 := normed_continuousOn_const (X := E3 × (ℝ × ℝ)) (F := E3 →L[ℝ] E3 →L[ℝ] ℝ)
    (s := K) innerCLM
  have hc1_sc : ContinuousOn (fun q : E3 × (ℝ × ℝ) =>
      -2 * r * (‖q.1 - r • spherePt q.2‖ ^ 2) ^ (-(3 / 2 : ℝ))) K :=
    continuousOn_const.mul hs3
  have hc1 := normed_continuousOn_smul hc1_sc hiy2
  have hc1'_sc : ContinuousOn (fun q : E3 × (ℝ × ℝ) =>
      6 * r * (‖q.1 - r • spherePt q.2‖ ^ 2) ^ (-(5 / 2 : ℝ))) K :=
    continuousOn_const.mul hs5
  have hc1' := normed_continuousOn_smul hc1'_sc hid
  have hc2_sc : ContinuousOn (fun q : E3 × (ℝ × ℝ) =>
      -3 * r * (r ^ 2 - ‖q.1‖ ^ 2) * (‖q.1 - r • spherePt q.2‖ ^ 2) ^ (-(5 / 2 : ℝ))) K :=
    (continuousOn_const.mul hA).mul hs5
  have hc2 := normed_continuousOn_smul hc2_sc hiy2
  have hc2'_a := normed_continuousOn_smul hc1'_sc hiy
  have hc2'_b_sc : ContinuousOn (fun q : E3 × (ℝ × ℝ) =>
      15 * r * (r ^ 2 - ‖q.1‖ ^ 2) * (‖q.1 - r • spherePt q.2‖ ^ 2) ^ (-(7 / 2 : ℝ))) K :=
    (continuousOn_const.mul hA).mul hs7
  have hc2'_b := normed_continuousOn_smul hc2'_b_sc hid
  have hc2' := normed_continuousOn_add hc2'_a hc2'_b
  have hpart1 := normed_continuousOn_add hc1 (continuousOn_smulRight_normed hc1' hiy)
  have hpart2 := normed_continuousOn_add hc2 (continuousOn_smulRight_normed hc2' hid)
  have hwt' : ContinuousOn (fun q : E3 × (ℝ × ℝ) => W (r • spherePt q.2) * Real.sin q.2.1) K :=
    (hwt_cont.comp continuous_snd).continuousOn
  simpa only [PK2] using normed_continuousOn_smul hwt' (normed_continuousOn_add hpart1 hpart2)

private lemma poissonIntegral_harmonicOnNhd {r : ℝ} (hr : 0 < r) {W : E3 → ℝ}
    (hW : ContinuousOn W (sphere 0 r)) :
    InnerProductSpace.HarmonicOnNhd (poissonIntegral r W) (ball 0 r) := by
  intro y₀ hy₀
  have hy₀_lt : ‖y₀‖ < r := mem_ball_zero_iff.mp hy₀
  let δ : ℝ := (r - ‖y₀‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdist_min : ∀ y ∈ closedBall y₀ δ, ∀ p : ℝ × ℝ, δ ≤ ‖y - r • spherePt p‖ := fun y hy p => by
    have hnorm_p : ‖r • spherePt p‖ = r := by
      rw [norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hr.le]
    have hy0_bd : ‖y‖ ≤ ‖y₀‖ + δ := by
      have hd : ‖y - y₀‖ ≤ δ := mem_closedBall_iff_norm.mp hy
      calc ‖y‖ = ‖y₀ + (y - y₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖y₀‖ + ‖y - y₀‖ := norm_add_le _ _
        _ ≤ ‖y₀‖ + δ := by linarith
    have hrev : ‖r • spherePt p‖ - ‖y‖ ≤ ‖r • spherePt p - y‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev, hnorm_p] at hrev
    dsimp [δ] at *
    linarith
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  let K : Set (E3 × (ℝ × ℝ)) := closedBall y₀ δ ×ˢ S
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hK_comp : IsCompact K := (isCompact_closedBall y₀ δ).prod hS_comp
  let wt : ℝ × ℝ → ℝ := fun p => W (r • spherePt p) * Real.sin p.1
  have hwt_cont : Continuous wt := by
    have hmem : ∀ p : ℝ × ℝ, r • spherePt p ∈ sphere (0 : E3) r := fun p => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hr.le]
    exact (hW.comp_continuous (continuous_spherePt.const_smul r) hmem).mul
      (Real.continuous_sin.comp continuous_fst)
  let F₀ : E3 → (ℝ × ℝ) → ℝ := fun y p => wt p * pk3 r y (r • spherePt p)
  let F₁ : E3 → (ℝ × ℝ) → (E3 →L[ℝ] ℝ) := fun y p => wt p • PK1 r y (r • spherePt p)
  let F₂ : E3 → (ℝ × ℝ) → (E3 →L[ℝ] E3 →L[ℝ] ℝ) := fun y p => wt p • PK2 r y (r • spherePt p)
  have hnorm_pos : ∀ q ∈ K, ‖q.1 - r • spherePt q.2‖ ^ 2 ≠ 0 := fun q hq => by
    have hpos : 0 < ‖q.1 - r • spherePt q.2‖ := lt_of_lt_of_le hδ (hdist_min q.1 hq.1 q.2)
    exact pow_ne_zero 2 hpos.ne'
  have hF0_cont_K : ContinuousOn (fun q : E3 × (ℝ × ℝ) => F₀ q.1 q.2) K :=
    PK0_continuousOn_K W hwt_cont y₀ hnorm_pos
  have hF1_cont_K : ContinuousOn (fun q : E3 × (ℝ × ℝ) => F₁ q.1 q.2) K :=
    PK1_continuousOn_K W hwt_cont y₀ hnorm_pos
  have hF2_cont_K : NormedContinuousOn (fun q : E3 × (ℝ × ℝ) => F₂ q.1 q.2) K :=
    PK2_continuousOn_K W hwt_cont y₀ hnorm_pos
  have hK_ne : K.Nonempty := ⟨(y₀, (0, 0)), mem_closedBall_self hδ.le,
    ⟨⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, by positivity⟩⟩⟩
  obtain ⟨q₁, _, hq₁⟩ := hK_comp.exists_isMaxOn hK_ne hF1_cont_K.norm
  obtain ⟨q₂, _, hq₂⟩ := hK_comp.exists_isMaxOn hK_ne (normed_continuousOn_norm hF2_cont_K)
  let C₁ : ℝ := ‖F₁ q₁.1 q₁.2‖
  let C₂ : ℝ := ‖F₂ q₂.1 q₂.2‖
  have hμS_eq : μS = (volume : Measure (ℝ × ℝ)).restrict S := by
    dsimp [μS, S]
    exact Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) _ _
  have : IsFiniteMeasure μS := by
    rw [hμS_eq]
    exact ⟨by rw [Measure.restrict_apply_univ]; exact hS_comp.measure_lt_top⟩
  have hF0_S : ∀ y ∈ closedBall y₀ δ, ContinuousOn (F₀ y) S := fun y hy => by
    have hpair : ContinuousOn (fun p : ℝ × ℝ => (y, p)) S := continuousOn_const.prodMk continuousOn_id
    have hcomp := hF0_cont_K.comp hpair (fun p hp => ⟨hy, hp⟩)
    exact hcomp
  have hF1_S : ∀ y ∈ closedBall y₀ δ, ContinuousOn (F₁ y) S := fun y hy => by
    have hpair : ContinuousOn (fun p : ℝ × ℝ => (y, p)) S := continuousOn_const.prodMk continuousOn_id
    have hcomp := hF1_cont_K.comp hpair (fun p hp => ⟨hy, hp⟩)
    exact hcomp
  have hF2_S : ∀ y ∈ closedBall y₀ δ, NormedContinuousOn (F₂ y) S := fun y hy => by
    have hpair : ContinuousOn (fun p : ℝ × ℝ => (y, p)) S := continuousOn_const.prodMk continuousOn_id
    have hcomp := normed_continuousOn_comp hF2_cont_K hpair (fun p hp => ⟨hy, hp⟩)
    exact hcomp
  have hF0_int : ∀ y ∈ ball y₀ δ, Integrable (F₀ y) μS := fun y hy => by
    rw [hμS_eq]
    exact (hF0_S y (ball_subset_closedBall hy)).integrableOn_compact hS_comp
  have hF1_int : ∀ y ∈ ball y₀ δ, Integrable (F₁ y) μS := fun y hy => by
    rw [hμS_eq]
    exact (hF1_S y (ball_subset_closedBall hy)).integrableOn_compact hS_comp
  have hF2_int : ∀ y ∈ ball y₀ δ, NormedIntegrable (F₂ y) μS := fun y hy => by
    rw [hμS_eq]
    exact normed_integrableOn_compact (volume : Measure (ℝ × ℝ)) hS_comp (hF2_S y (ball_subset_closedBall hy))
  have h_ne : ∀ x ∈ ball y₀ δ, ∀ p : ℝ × ℝ, x ≠ r • spherePt p := fun x hx p heq => by
    have := hdist_min x (ball_subset_closedBall hx) p
    rw [heq, sub_self, norm_zero] at this
    linarith
  have hasFDerivAt_int0 : ∀ y ∈ ball y₀ δ,
      HasFDerivAt (fun x => ∫ p, F₀ x p ∂μS) (∫ p, F₁ y p ∂μS) y := fun y hy => by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F₀) (F' := F₁) (bound := fun _ => C₁)
      (s := ball y₀ δ) (isOpen_ball.mem_nhds hy)
      (Filter.Eventually.mono (isOpen_ball.mem_nhds hy) fun x hx => (hF0_int x hx).aestronglyMeasurable)
      (hF0_int y hy) (hF1_int y hy).aestronglyMeasurable ?_ (integrable_const C₁) ?_
    · rw [hμS_eq]
      exact ae_restrict_of_forall_mem hS_comp.measurableSet fun p hp x hx =>
        isMaxOn_iff.mp hq₁ (x, p) ⟨ball_subset_closedBall hx, hp⟩
    · exact ae_of_all _ fun p x hx =>
        (hasFDerivAt_pk3 r (h_ne x hx p)).const_mul (wt p)
  have hasFDerivAt_int1 : ∀ y ∈ ball y₀ δ,
      HasFDerivAt (fun x => ∫ p, F₁ x p ∂μS) (∫ p, F₂ y p ∂μS) y := fun y hy => by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F₁) (F' := F₂) (bound := fun _ => C₂)
      (s := ball y₀ δ) (isOpen_ball.mem_nhds hy)
      (Filter.Eventually.mono (isOpen_ball.mem_nhds hy) fun x hx => (hF1_int x hx).aestronglyMeasurable)
      (hF1_int y hy) (hF2_int y hy).aestronglyMeasurable ?_ (integrable_const C₂) ?_
    · rw [hμS_eq]
      exact ae_restrict_of_forall_mem hS_comp.measurableSet fun p hp x hx =>
        isMaxOn_iff.mp hq₂ (x, p) ⟨ball_subset_closedBall hx, hp⟩
    · exact ae_of_all _ fun p x hx =>
        (hasFDerivAt_PK1 r (h_ne x hx p)).const_smul (wt p)
  have hcont_int2 : NormedContinuousOn (fun x => ∫ p, F₂ x p ∂μS) (ball y₀ δ) := by
    refine normed_continuousOn_of_dominated (F := F₂) (bound := fun _ => C₂) (s := ball y₀ δ)
      (fun x hx => (hF2_int x hx).aestronglyMeasurable)
      (fun x hx => by
        rw [hμS_eq]
        exact ae_restrict_of_forall_mem hS_comp.measurableSet fun p hp =>
          isMaxOn_iff.mp hq₂ (x, p) ⟨ball_subset_closedBall hx, hp⟩)
      (integrable_const C₂) ?_
    rw [hμS_eq]
    exact ae_restrict_of_forall_mem hS_comp.measurableSet fun p hp => by
      have hpair : ContinuousOn (fun x : E3 => (x, p)) (ball y₀ δ) := continuousOn_id.prodMk continuousOn_const
      have hcomp := normed_continuousOn_comp hF2_cont_K hpair (fun x hx => ⟨ball_subset_closedBall hx, hp⟩)
      exact hcomp
  let I : E3 → ℝ := fun x => ∫ p, F₀ x p ∂μS
  have hI_cd1 : ∀ y ∈ ball y₀ δ, ContDiffAt ℝ 1 (fun x => ∫ p, F₁ x p ∂μS) y := fun y hy => by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fun x => ∫ p, F₂ x p ∂μS,
      ⟨ball y₀ δ, isOpen_ball.mem_nhds hy, hasFDerivAt_int1⟩,
      contDiffAt_zero_of_normedContinuousOn hcont_int2 (isOpen_ball.mem_nhds hy)⟩
  have hI_cd2 : ∀ y ∈ ball y₀ δ, ContDiffAt ℝ 2 I y := fun y hy => by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fun x => ∫ p, F₁ x p ∂μS,
      ⟨ball y₀ δ, isOpen_ball.mem_nhds hy, hasFDerivAt_int0⟩, hI_cd1 y hy⟩
  have hP_eq : poissonIntegral r W = fun x => (4 * Real.pi)⁻¹ * I x := by
    ext x
    dsimp [poissonIntegral, sphereAvg, I, F₀, wt]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    ring
  have hf1_eq : ∀ y ∈ ball y₀ δ, fderiv ℝ I =ᶠ[𝓝 y] fun x => ∫ p, F₁ x p ∂μS := fun y hy =>
    Filter.Eventually.mono (isOpen_ball.mem_nhds hy) fun x hx =>
      (hasFDerivAt_int0 x hx).fderiv
  have hf2_eq : ∀ y ∈ ball y₀ δ, fderiv ℝ (fderiv ℝ I) y = ∫ p, F₂ y p ∂μS := fun y hy => by
    rw [(hf1_eq y hy).fderiv_eq, (hasFDerivAt_int1 y hy).fderiv]
  have hlap_I : ∀ y ∈ ball y₀ δ, Δ I y = 0 := fun y hy => by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ eBasis]
    have hF2y : NormedIntegrable (F₂ y) μS := hF2_int y hy
    have hterm : ∀ i : Fin 3, iteratedFDeriv ℝ 2 I y ![eBasis i, eBasis i] =
        ∫ p, F₂ y p (eBasis i) (eBasis i) ∂μS := fun i => by
      rw [iteratedFDeriv_two_apply, hf2_eq y hy]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h_app1 : (∫ p, F₂ y p ∂μS) (eBasis i) = ∫ p, F₂ y p (eBasis i) ∂μS :=
        ContinuousLinearMap.integral_apply hF2y (eBasis i)
      have h_int1 : Integrable (fun p => F₂ y p (eBasis i)) μS :=
        normed_integrable_apply hF2y (eBasis i)
      rw [h_app1, ContinuousLinearMap.integral_apply h_int1 (eBasis i)]
    simp_rw [hterm]
    have h_int2 : ∀ i : Fin 3, Integrable (fun p => F₂ y p (eBasis i) (eBasis i)) μS := fun i =>
      normed_integrable_apply (normed_integrable_apply hF2y (eBasis i)) (eBasis i)
    rw [← integral_finsetSum _ fun i _ => h_int2 i]
    have hzero_fn : (fun p => ∑ i : Fin 3, F₂ y p (eBasis i) (eBasis i)) = fun _ => (0 : ℝ) := by
      ext p
      dsimp [F₂]
      simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
      have hz_norm : ‖r • spherePt p‖ = r := by
        rw [norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hr.le]
      rw [trace_PK2_eq_zero r hz_norm (h_ne y hy p), mul_zero]
    rw [hzero_fn, integral_zero]
  refine ⟨?_, ?_⟩
  · rw [hP_eq]
    exact (hI_cd2 y₀ (mem_ball_self hδ)).const_smul (4 * Real.pi)⁻¹
  · rw [hP_eq]
    refine Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun y hy => ?_
    change Δ (((4 * Real.pi)⁻¹ : ℝ) • I) y = 0
    rw [laplacian_smul]
    · rw [hlap_I y hy, smul_zero]
    · exact hI_cd2 y hy

private lemma pk3_zero {r : ℝ} (hr : 0 < r) {z : E3} (hz : ‖z‖ = r) : pk3 r 0 z = 1 := by
  dsimp [pk3]
  rw [norm_zero, zero_sub, norm_neg, hz, zero_pow two_ne_zero, sub_zero]
  have hpow : (r ^ 2) ^ (-(3 / 2 : ℝ)) = (r ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    norm_num
  rw [hpow]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp

private lemma poissonIntegral_continuousOn_closedBall {r : ℝ} (hr : 0 < r) {W : E3 → ℝ}
    (hW : ContinuousOn W (sphere 0 r)) :
    ContinuousOn (fun y => if ‖y‖ < r then poissonIntegral r W y else W y) (closedBall 0 r) := by
  let P_ext : E3 → ℝ := fun y => if ‖y‖ < r then poissonIntegral r W y else W y
  have h_harm := poissonIntegral_harmonicOnNhd hr hW
  have h_cont_int : ContinuousOn (poissonIntegral r W) (ball 0 r) := h_harm.continuousOn
  intro y hy
  by_cases hy_in : ‖y‖ < r
  · have hmem : ball (0 : E3) r ∈ 𝓝 y := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy_in)
    have hev : P_ext =ᶠ[𝓝 y] poissonIntegral r W := Filter.Eventually.mono hmem fun z hz =>
      if_pos (mem_ball_zero_iff.mp hz)
    have hc_at : ContinuousAt P_ext y :=
      ((h_cont_int y (mem_ball_zero_iff.mpr hy_in)).continuousAt hmem).congr hev.symm
    exact hc_at.continuousWithinAt
  · have hy_le : ‖y‖ ≤ r := mem_closedBall_zero_iff.mp hy
    have hy_norm : ‖y‖ = r := le_antisymm hy_le (not_lt.mp hy_in)
    have hy_sph : y ∈ sphere (0 : E3) r := mem_sphere_zero_iff_norm.mpr hy_norm
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hW_y : ContinuousWithinAt W (sphere 0 r) y := hW y hy_sph
    obtain ⟨η, hη, hW_eta⟩ := Metric.continuousWithinAt_iff.mp hW_y (ε / 2) (by linarith)
    have hcomp_sph : IsCompact (sphere (0 : E3) r) := isCompact_sphere 0 r
    have hne_sph : (sphere (0 : E3) r).Nonempty := ⟨y, hy_sph⟩
    obtain ⟨z_max, _, hz_bd⟩ := hcomp_sph.exists_isMaxOn hne_sph hW.norm
    let M : ℝ := ‖W z_max‖
    have hM_nonneg : 0 ≤ M := norm_nonneg _
    have hW_bd : ∀ z ∈ sphere (0 : E3) r, |W z| ≤ M := fun z hz => by
      dsimp [M]
      rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact hz_bd hz
    let K_err : ℝ := 2 * (M + 1) * r / (η / 2) ^ 3
    have hK_pos : 0 < K_err := by positivity
    let δ₁ : ℝ := min (η / 2) (ε / (4 * r * K_err + 1))
    have hδ₁ : 0 < δ₁ := lt_min (by positivity) (by positivity)
    refine ⟨δ₁, hδ₁, fun x hx hxy => ?_⟩
    by_cases hx_in : ‖x‖ < r
    · have hx_ball : x ∈ ball (0 : E3) r := mem_ball_zero_iff.mpr hx_in
      have hx_norm_diff : r - ‖x‖ ≤ δ₁ := by
        have htri : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
        rw [dist_eq_norm, norm_sub_rev] at hxy
        rw [hy_norm] at htri
        linarith
      have hP_x : P_ext x = poissonIntegral r W x := if_pos hx_in
      have hP_y : P_ext y = W y := if_neg hy_in
      let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
      have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
      have hμS_eq : μS = (volume : Measure (ℝ × ℝ)).restrict S := by
        dsimp [μS, S]
        exact Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) _ _
      have hmem_s : ∀ p : ℝ × ℝ, r • spherePt p ∈ sphere (0 : E3) r := fun p => by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hr.le]
      have hnpos : ∀ p : ℝ × ℝ, ‖x - r • spherePt p‖ ^ 2 ≠ 0 := fun p => by
        have := norm_sub_norm_le (r • spherePt p) x
        rw [norm_sub_rev, norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hr.le] at this
        have : 0 < ‖x - r • spherePt p‖ := by linarith
        positivity
      have hdiff_x : Continuous (fun p : ℝ × ℝ => x - r • spherePt p) :=
        continuous_const.sub (continuous_spherePt.const_smul r)
      have hpk_cont : Continuous (fun p : ℝ × ℝ => pk3 r x (r • spherePt p) * Real.sin p.1) := by
        dsimp [pk3]
        exact (continuous_const.mul ((hdiff_x.norm.pow 2).rpow_const fun p => Or.inl (hnpos p))).mul
          (Real.continuous_sin.comp continuous_fst)
      have hW_cont : Continuous (fun p : ℝ × ℝ => W (r • spherePt p)) :=
        hW.comp_continuous (continuous_spherePt.const_smul r) hmem_s
      have hpk_int : Integrable (fun p : ℝ × ℝ => pk3 r x (r • spherePt p) * Real.sin p.1) μS := by
        rw [hμS_eq]; exact hpk_cont.continuousOn.integrableOn_compact hS_comp
      have hI1 : Integrable (fun p => pk3 r x (r • spherePt p) * W (r • spherePt p) * Real.sin p.1) μS := by
        rw [hμS_eq]
        have heq1 : (fun p => pk3 r x (r • spherePt p) * W (r • spherePt p) * Real.sin p.1) =
            fun p => W (r • spherePt p) * (pk3 r x (r • spherePt p) * Real.sin p.1) := by ext p; ring
        rw [heq1]
        exact (hW_cont.mul hpk_cont).continuousOn.integrableOn_compact hS_comp
      have hI2 : Integrable (fun p => pk3 r x (r • spherePt p) * W y * Real.sin p.1) μS := by
        rw [hμS_eq]
        have heq2 : (fun p => pk3 r x (r • spherePt p) * W y * Real.sin p.1) =
            fun p => W y * (pk3 r x (r • spherePt p) * Real.sin p.1) := by ext p; ring
        rw [heq2]
        exact (continuous_const.mul hpk_cont).continuousOn.integrableOn_compact hS_comp
      have h_avg1 : poissonIntegral r (fun _ => W y) x = W y := by
        dsimp [poissonIntegral]
        have havg_pk : sphereAvg (fun ω => pk3 r x (r • ω) * W y) =
            W y * sphereAvg (fun ω => pk3 r x (r • ω)) := by
          dsimp [sphereAvg]
          have h1 : (fun p : ℝ × ℝ => pk3 r x (r • spherePt p) * W y * Real.sin p.1) =
              fun p => W y * (pk3 r x (r • spherePt p) * Real.sin p.1) := by ext p; ring
          rw [h1, integral_const_mul]
          ring
        rw [havg_pk, sphereAvg_pk3 r hr x hx_ball, mul_one]
      have h_diff_eq : P_ext x - P_ext y =
          sphereAvg (fun ω => pk3 r x (r • ω) * (W (r • ω) - W y)) := by
        rw [hP_x, hP_y]
        have heq_sub : poissonIntegral r W x - W y =
            poissonIntegral r W x - poissonIntegral r (fun _ => W y) x := by
          rw [h_avg1]
        rw [heq_sub]
        dsimp [poissonIntegral, sphereAvg]
        rw [← mul_sub, ← integral_sub hI1 hI2]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        dsimp only; ring
      have hpw_bd : ∀ p ∈ S,
          ‖pk3 r x (r • spherePt p) * (W (r • spherePt p) - W y) * Real.sin p.1‖ ≤
            (ε / 2) * (pk3 r x (r • spherePt p) * Real.sin p.1) +
            K_err * (r ^ 2 - ‖x‖ ^ 2) * Real.sin p.1 := by
        intro p hp
        let z : E3 := r • spherePt p
        have hz_sph : z ∈ sphere (0 : E3) r := hmem_s p
        have hsin_nn : 0 ≤ Real.sin p.1 := Real.sin_nonneg_of_nonneg_of_le_pi hp.1.1 hp.1.2
        have hpk_nn : 0 ≤ pk3 r x z := pk3_nonneg hr hx_ball
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hpk_nn, abs_of_nonneg hsin_nn]
        have h1_nn : 0 ≤ (ε / 2) * (pk3 r x z * Real.sin p.1) := by positivity
        have h2_nn : 0 ≤ K_err * (r ^ 2 - ‖x‖ ^ 2) * Real.sin p.1 := by
          have : 0 < r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
          positivity
        by_cases hzy : dist z y < η
        · have hW_le : |W z - W y| ≤ ε / 2 := (hW_eta hz_sph hzy).le
          calc pk3 r x z * |W z - W y| * Real.sin p.1
              ≤ pk3 r x z * (ε / 2) * Real.sin p.1 := by gcongr
            _ = (ε / 2) * (pk3 r x z * Real.sin p.1) := by ring
            _ ≤ (ε / 2) * (pk3 r x z * Real.sin p.1) + K_err * (r ^ 2 - ‖x‖ ^ 2) * Real.sin p.1 :=
              le_add_of_nonneg_right h2_nn
        · push Not at hzy
          have hzx : η / 2 ≤ ‖x - z‖ := by
            have htri : dist z y ≤ ‖z - x‖ + dist x y := by
              rw [dist_eq_norm, dist_eq_norm]
              calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by rw [sub_add_sub_cancel]
                _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
            have hxy' : dist x y ≤ η / 2 := (lt_of_lt_of_le hxy (min_le_left _ _)).le
            rw [norm_sub_rev] at htri
            linarith
          have hxz_sq : (η / 2) ^ 2 ≤ ‖x - z‖ ^ 2 := by
            have : 0 ≤ η / 2 := by positivity
            nlinarith
          have hrpow_le : (‖x - z‖ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ ((η / 2) ^ 3)⁻¹ := by
            have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (η / 2) ^ 2)
              hxz_sq (by norm_num : -(3 / 2 : ℝ) ≤ 0)
            have h2 : ((η / 2) ^ 2) ^ (-(3 / 2 : ℝ)) = ((η / 2) ^ 3)⁻¹ := by
              rw [← Real.rpow_natCast (η / 2) 2, ← Real.rpow_mul (by positivity)]
              norm_num
            exact h1.trans_eq h2
          have hW_diff_bd : |W z - W y| ≤ 2 * (M + 1) := by
            have htri := abs_sub (W z) (W y)
            have hWz := hW_bd z hz_sph
            have hWy := hW_bd y hy_sph
            linarith
          have hpk_bd : pk3 r x z * |W z - W y| ≤ K_err * (r ^ 2 - ‖x‖ ^ 2) := by
            dsimp [pk3, K_err]
            have hsub_pos : 0 < r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, hx_in]
            have hrx : 0 ≤ r * (r ^ 2 - ‖x‖ ^ 2) := mul_nonneg hr.le hsub_pos.le
            calc r * (r ^ 2 - ‖x‖ ^ 2) * (‖x - z‖ ^ 2) ^ (-(3 / 2 : ℝ)) * |W z - W y|
                ≤ r * (r ^ 2 - ‖x‖ ^ 2) * ((η / 2) ^ 3)⁻¹ * (2 * (M + 1)) := by
                  gcongr
              _ = 2 * (M + 1) * r / (η / 2) ^ 3 * (r ^ 2 - ‖x‖ ^ 2) := by ring
          calc pk3 r x z * |W z - W y| * Real.sin p.1
              ≤ K_err * (r ^ 2 - ‖x‖ ^ 2) * Real.sin p.1 := by gcongr
            _ ≤ (ε / 2) * (pk3 r x z * Real.sin p.1) + K_err * (r ^ 2 - ‖x‖ ^ 2) * Real.sin p.1 :=
              le_add_of_nonneg_left h1_nn
      have h_rhs1_int : Integrable (fun p : ℝ × ℝ => (ε / 2) * (pk3 r x (r • spherePt p) * Real.sin p.1)) μS :=
        hpk_int.const_mul (ε / 2)
      have h_rhs2_int : Integrable (fun p : ℝ × ℝ => K_err * (r ^ 2 - ‖x‖ ^ 2) * Real.sin p.1) μS := by
        rw [hμS_eq]
        exact (continuous_const.mul (Real.continuous_sin.comp continuous_fst)).continuousOn.integrableOn_compact hS_comp
      have h_sub_int : Integrable (fun p => pk3 r x (r • spherePt p) * (W (r • spherePt p) - W y) * Real.sin p.1) μS := by
        have heq : (fun p => pk3 r x (r • spherePt p) * (W (r • spherePt p) - W y) * Real.sin p.1) =
            fun p => pk3 r x (r • spherePt p) * W (r • spherePt p) * Real.sin p.1 -
              pk3 r x (r • spherePt p) * W y * Real.sin p.1 := by ext p; ring
        rw [heq]; exact hI1.sub hI2
      have h_int_bd : |∫ p, pk3 r x (r • spherePt p) * (W (r • spherePt p) - W y) * Real.sin p.1 ∂μS| ≤
          (ε / 2) * ∫ p, pk3 r x (r • spherePt p) * Real.sin p.1 ∂μS +
            K_err * (r ^ 2 - ‖x‖ ^ 2) * ∫ p, 1 * Real.sin p.1 ∂μS := by
        calc |∫ p, pk3 r x (r • spherePt p) * (W (r • spherePt p) - W y) * Real.sin p.1 ∂μS|
            = ‖∫ p, pk3 r x (r • spherePt p) * (W (r • spherePt p) - W y) * Real.sin p.1 ∂μS‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ p, ‖pk3 r x (r • spherePt p) * (W (r • spherePt p) - W y) * Real.sin p.1‖ ∂μS :=
            norm_integral_le_integral_norm _
          _ ≤ ∫ p, ((ε / 2) * (pk3 r x (r • spherePt p) * Real.sin p.1) +
                K_err * (r ^ 2 - ‖x‖ ^ 2) * Real.sin p.1) ∂μS := by
            refine integral_mono_ae h_sub_int.norm (h_rhs1_int.add h_rhs2_int) ?_
            rw [hμS_eq]
            exact ae_restrict_of_forall_mem hS_comp.measurableSet hpw_bd
          _ = (ε / 2) * ∫ p, pk3 r x (r • spherePt p) * Real.sin p.1 ∂μS +
                K_err * (r ^ 2 - ‖x‖ ^ 2) * ∫ p, 1 * Real.sin p.1 ∂μS := by
            rw [integral_add h_rhs1_int h_rhs2_int, integral_const_mul]
            congr 1
            have heq : (fun p : ℝ × ℝ => K_err * (r ^ 2 - ‖x‖ ^ 2) * Real.sin p.1) =
                fun p => (K_err * (r ^ 2 - ‖x‖ ^ 2)) * (1 * Real.sin p.1) := by ext p; ring
            rw [heq, integral_const_mul]
      have h_dist_bd : |P_ext x - P_ext y| ≤ ε / 2 + K_err * (r ^ 2 - ‖x‖ ^ 2) := by
        rw [h_diff_eq]
        dsimp [sphereAvg]
        rw [abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi)⁻¹)]
        have h1 := mul_le_mul_of_nonneg_left h_int_bd (by positivity : 0 ≤ (4 * Real.pi)⁻¹)
        have hs1 : (4 * Real.pi)⁻¹ * ∫ p, pk3 r x (r • spherePt p) * Real.sin p.1 ∂μS = 1 :=
          sphereAvg_pk3 r hr x hx_ball
        have hs2 : (4 * Real.pi)⁻¹ * ∫ p, 1 * Real.sin p.1 ∂μS = 1 :=
          sphereAvg_const 1
        calc (4 * Real.pi)⁻¹ * |∫ p, pk3 r x (r • spherePt p) * (W (r • spherePt p) - W y) * Real.sin p.1 ∂μS|
            ≤ (ε / 2) * ((4 * Real.pi)⁻¹ * ∫ p, pk3 r x (r • spherePt p) * Real.sin p.1 ∂μS) +
                K_err * (r ^ 2 - ‖x‖ ^ 2) * ((4 * Real.pi)⁻¹ * ∫ p, 1 * Real.sin p.1 ∂μS) := by
              linarith
          _ = ε / 2 + K_err * (r ^ 2 - ‖x‖ ^ 2) := by rw [hs1, hs2]; ring
      have hr2_le : r ^ 2 - ‖x‖ ^ 2 ≤ 2 * r * δ₁ := by
        have h1 : r + ‖x‖ ≤ 2 * r := by linarith
        have h2 : 0 ≤ r - ‖x‖ := by linarith
        nlinarith
      have h_err_lt : K_err * (r ^ 2 - ‖x‖ ^ 2) < ε / 2 := by
        have hδ_le : δ₁ ≤ ε / (4 * r * K_err + 1) := min_le_right _ _
        have hden : 0 < 4 * r * K_err + 1 := by positivity
        have h1 : K_err * (r ^ 2 - ‖x‖ ^ 2) ≤ 2 * r * K_err * (ε / (4 * r * K_err + 1)) := by
          have : K_err * (r ^ 2 - ‖x‖ ^ 2) ≤ K_err * (2 * r * δ₁) := by gcongr
          calc K_err * (r ^ 2 - ‖x‖ ^ 2) ≤ 2 * r * K_err * δ₁ := by linarith
            _ ≤ 2 * r * K_err * (ε / (4 * r * K_err + 1)) := by gcongr
        have h2 : 2 * r * K_err * (ε / (4 * r * K_err + 1)) < ε / 2 := by
          have : 2 * r * K_err * ε * 2 < ε * (4 * r * K_err + 1) := by nlinarith
          rw [mul_div_assoc', div_lt_div_iff₀ hden two_pos]
          linarith
        linarith
      rw [Real.dist_eq]
      linarith
    · rw [Real.dist_eq, if_neg hx_in, if_neg hy_in]
      have hx_sph : x ∈ sphere (0 : E3) r :=
        mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp hx) (not_lt.mp hx_in))
      exact (hW_eta hx_sph (lt_of_lt_of_le hxy (by linarith [min_le_left (η / 2) (ε / (4 * r * K_err + 1))]))).trans_le (by linarith)

private lemma harmonic_eq_poissonIntegral {r : ℝ} (hr : 0 < r) {W : E3 → ℝ}
    (hW_harm : InnerProductSpace.HarmonicOnNhd W (ball 0 r))
    (hW_cont : ContinuousOn W (closedBall 0 r)) :
    ∀ y ∈ ball (0 : E3) r, W y = poissonIntegral r W y := by
  let P_ext : E3 → ℝ := fun y => if ‖y‖ < r then poissonIntegral r W y else W y
  have hP_harm : InnerProductSpace.HarmonicOnNhd P_ext (ball 0 r) := by
    intro y hy
    have hev : P_ext =ᶠ[𝓝 y] poissonIntegral r W :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hy) fun z hz => if_pos (mem_ball_zero_iff.mp hz)
    have hp := poissonIntegral_harmonicOnNhd hr (hW_cont.mono sphere_subset_closedBall) y hy
    refine ⟨hp.1.congr_of_eventuallyEq hev, ?_⟩
    have hlap_eq : Δ P_ext =ᶠ[𝓝 y] Δ (poissonIntegral r W) := by
      have hev_cb : ∀ᶠ z in 𝓝 y, P_ext =ᶠ[𝓝 z] poissonIntegral r W :=
        eventually_eventually_nhds.mpr hev
      filter_upwards [hev_cb] with z hz
      simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ eBasis]
      congr 1
      ext i
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      have hev2 : ∀ᶠ w in 𝓝 z, fderiv ℝ P_ext w = fderiv ℝ (poissonIntegral r W) w :=
        (eventually_eventually_nhds.mpr hz).mono fun _ hw =>
          Filter.EventuallyEq.fderiv_eq hw
      rw [Filter.EventuallyEq.fderiv_eq hev2]
    exact hlap_eq.trans hp.2
  have hP_cont : ContinuousOn P_ext (closedBall 0 r) :=
    poissonIntegral_continuousOn_closedBall hr (hW_cont.mono sphere_subset_closedBall)
  have hdiff_harm : InnerProductSpace.HarmonicOnNhd (W - P_ext) (ball 0 r) :=
    hW_harm.sub hP_harm
  have hdiff_cont : ContinuousOn (W - P_ext) (closedBall 0 r) :=
    hW_cont.sub hP_cont
  have hdiff_bd : ∀ z ∈ sphere (0 : E3) r, (W - P_ext) z = 0 := fun z hz => by
    have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    dsimp [P_ext]
    rw [if_neg (by linarith), sub_self]
  intro y hy
  have hzero := harmonic_eq_zero_of_boundary_zero hr hdiff_harm hdiff_cont hdiff_bd y hy
  have hsub : W y - P_ext y = 0 := hzero
  have hy_lt : ‖y‖ < r := mem_ball_zero_iff.mp hy
  dsimp [P_ext] at hsub
  rw [if_pos hy_lt] at hsub
  linarith

private lemma harnack_E3_zero {R : ℝ} (hR : 0 < R) {W : E3 → ℝ}
    (hW : InnerProductSpace.HarmonicOnNhd W (ball 0 R))
    (hpos : ∀ y ∈ ball (0 : E3) R, 0 < W y) {x : E3} (hx : x ∈ ball (0 : E3) R) :
    R * (R - ‖x‖) / (R + ‖x‖) ^ 2 * W 0 ≤ W x ∧
      W x ≤ R * (R + ‖x‖) / (R - ‖x‖) ^ 2 * W 0 := by
  have hx_lt : ‖x‖ < R := mem_ball_zero_iff.mp hx
  have hr_bd : ∀ r ∈ Set.Ioo ‖x‖ R,
      r * (r - ‖x‖) / (r + ‖x‖) ^ 2 * W 0 ≤ W x ∧
        W x ≤ r * (r + ‖x‖) / (r - ‖x‖) ^ 2 * W 0 := by
    intro r ⟨hxr, hrR⟩
    have hr : 0 < r := lt_of_le_of_lt (norm_nonneg x) hxr
    have hx_r : x ∈ ball (0 : E3) r := mem_ball_zero_iff.mpr hxr
    have hcb_sub : closedBall (0 : E3) r ⊆ ball (0 : E3) R := closedBall_subset_ball hrR
    have hW_harm_r : InnerProductSpace.HarmonicOnNhd W (ball 0 r) := fun y hy =>
      hW y (ball_subset_ball hrR.le hy)
    have hW_cont_r : ContinuousOn W (closedBall 0 r) := hW.continuousOn.mono hcb_sub
    have hWx_eq : W x = poissonIntegral r W x := harmonic_eq_poissonIntegral hr hW_harm_r hW_cont_r x hx_r
    have hW0_eq : W 0 = sphereAvg (fun ω => W (r • ω)) := by
      have h0 := harmonic_eq_poissonIntegral hr hW_harm_r hW_cont_r 0 (mem_ball_self hr)
      rw [h0]
      dsimp [poissonIntegral, sphereAvg]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      have hzn : ‖r • spherePt p‖ = r := by
        rw [norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hr.le]
      dsimp only
      rw [pk3_zero hr hzn, one_mul]
    let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
    have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
    have hμS_eq : μS = (volume : Measure (ℝ × ℝ)).restrict S := by
      dsimp [μS, S]
      exact Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) _ _
    have hmem_s : ∀ p : ℝ × ℝ, r • spherePt p ∈ closedBall (0 : E3) r := fun p => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hr.le]
    have hW_cont : Continuous (fun p : ℝ × ℝ => W (r • spherePt p)) :=
      hW_cont_r.comp_continuous (continuous_spherePt.const_smul r) hmem_s
    have hW_avg_int : Integrable (fun p : ℝ × ℝ => W (r • spherePt p) * Real.sin p.1) μS := by
      rw [hμS_eq]
      exact (hW_cont.mul (Real.continuous_sin.comp continuous_fst)).continuousOn.integrableOn_compact hS_comp
    have hnpos : ∀ p : ℝ × ℝ, ‖x - r • spherePt p‖ ^ 2 ≠ 0 := fun p => by
      have := norm_sub_norm_le (r • spherePt p) x
      rw [norm_sub_rev, norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hr.le] at this
      have : 0 < ‖x - r • spherePt p‖ := by linarith
      positivity
    have hdiff_x : Continuous (fun p : ℝ × ℝ => x - r • spherePt p) :=
      continuous_const.sub (continuous_spherePt.const_smul r)
    have hpk_cont : Continuous (fun p : ℝ × ℝ => pk3 r x (r • spherePt p)) := by
      dsimp [pk3]
      exact continuous_const.mul ((hdiff_x.norm.pow 2).rpow_const fun p => Or.inl (hnpos p))
    have hP_int : Integrable (fun p : ℝ × ℝ => pk3 r x (r • spherePt p) * W (r • spherePt p) * Real.sin p.1) μS := by
      rw [hμS_eq]
      exact ((hpk_cont.mul hW_cont).mul (Real.continuous_sin.comp continuous_fst)).continuousOn.integrableOn_compact hS_comp
    have hpk_bounds : ∀ p : ℝ × ℝ,
        r * (r - ‖x‖) / (r + ‖x‖) ^ 2 ≤ pk3 r x (r • spherePt p) ∧
          pk3 r x (r • spherePt p) ≤ r * (r + ‖x‖) / (r - ‖x‖) ^ 2 := fun p => by
      let z : E3 := r • spherePt p
      have hzn : ‖z‖ = r := by rw [norm_smul, norm_spherePt, mul_one, Real.norm_of_nonneg hr.le]
      have hlow_d : r - ‖x‖ ≤ ‖x - z‖ := by
        have := norm_sub_norm_le z x
        rwa [norm_sub_rev, hzn] at this
      have hupp_d : ‖x - z‖ ≤ r + ‖x‖ := by
        calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
          _ = r + ‖x‖ := by rw [hzn]; ring
      have hrmx : 0 < r - ‖x‖ := sub_pos.mpr hxr
      have hrpx : 0 < r + ‖x‖ := by positivity
      have hxz_pos : 0 < ‖x - z‖ := lt_of_lt_of_le hrmx hlow_d
      have hrpow_low : ((r + ‖x‖) ^ 3)⁻¹ ≤ (‖x - z‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
        have hsq : ‖x - z‖ ^ 2 ≤ (r + ‖x‖) ^ 2 := by nlinarith
        have h1 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxz_pos) hsq (by norm_num : -(3 / 2 : ℝ) ≤ 0)
        have h2 : ((r + ‖x‖) ^ 2) ^ (-(3 / 2 : ℝ)) = ((r + ‖x‖) ^ 3)⁻¹ := by
          rw [← Real.rpow_natCast (r + ‖x‖) 2, ← Real.rpow_mul hrpx.le]
          norm_num
        exact h2.symm.trans_le h1
      have hrpow_upp : (‖x - z‖ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ ((r - ‖x‖) ^ 3)⁻¹ := by
        have hsq : (r - ‖x‖) ^ 2 ≤ ‖x - z‖ ^ 2 := by nlinarith
        have h1 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hrmx) hsq (by norm_num : -(3 / 2 : ℝ) ≤ 0)
        have h2 : ((r - ‖x‖) ^ 2) ^ (-(3 / 2 : ℝ)) = ((r - ‖x‖) ^ 3)⁻¹ := by
          rw [← Real.rpow_natCast (r - ‖x‖) 2, ← Real.rpow_mul hrmx.le]
          norm_num
        exact h1.trans_eq h2
      have hsub_pos : 0 < r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, hxr]
      have hrx_nn : 0 ≤ r * (r ^ 2 - ‖x‖ ^ 2) := mul_nonneg hr.le hsub_pos.le
      dsimp [pk3]
      constructor
      · have hmul := mul_le_mul_of_nonneg_left hrpow_low hrx_nn
        refine hmul.trans_eq' ?_
        have hne : r + ‖x‖ ≠ 0 := hrpx.ne'
        field_simp
        ring
      · have hmul := mul_le_mul_of_nonneg_left hrpow_upp hrx_nn
        refine hmul.trans_eq ?_
        have hne : r - ‖x‖ ≠ 0 := hrmx.ne'
        field_simp
        ring
    let c_low : ℝ := r * (r - ‖x‖) / (r + ‖x‖) ^ 2
    let c_upp : ℝ := r * (r + ‖x‖) / (r - ‖x‖) ^ 2
    constructor
    · rw [hWx_eq, hW0_eq]
      dsimp [poissonIntegral, sphereAvg]
      rw [← mul_assoc, mul_comm c_low (4 * Real.pi)⁻¹, mul_assoc]
      conv_lhs => rw [← integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (4 * Real.pi)⁻¹)
      refine integral_mono_ae (hW_avg_int.const_mul c_low) hP_int ?_
      rw [hμS_eq]
      refine ae_restrict_of_forall_mem hS_comp.measurableSet fun p hp => ?_
      have hsin_nn : 0 ≤ Real.sin p.1 := Real.sin_nonneg_of_nonneg_of_le_pi hp.1.1 hp.1.2
      have hW_pos : 0 ≤ W (r • spherePt p) := (hpos _ (hcb_sub (hmem_s p))).le
      have h1 := mul_le_mul_of_nonneg_right (hpk_bounds p).1 hW_pos
      have h2 := mul_le_mul_of_nonneg_right h1 hsin_nn
      simpa only [mul_assoc] using h2
    · rw [hWx_eq, hW0_eq]
      dsimp [poissonIntegral, sphereAvg]
      rw [← mul_assoc, mul_comm c_upp (4 * Real.pi)⁻¹, mul_assoc]
      conv_rhs => rw [← integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (4 * Real.pi)⁻¹)
      refine integral_mono_ae hP_int (hW_avg_int.const_mul c_upp) ?_
      rw [hμS_eq]
      refine ae_restrict_of_forall_mem hS_comp.measurableSet fun p hp => ?_
      have hsin_nn : 0 ≤ Real.sin p.1 := Real.sin_nonneg_of_nonneg_of_le_pi hp.1.1 hp.1.2
      have hW_pos : 0 ≤ W (r • spherePt p) := (hpos _ (hcb_sub (hmem_s p))).le
      have h1 := mul_le_mul_of_nonneg_right (hpk_bounds p).2 hW_pos
      have h2 := mul_le_mul_of_nonneg_right h1 hsin_nn
      simpa only [mul_assoc] using h2
  have hfilt : ∀ᶠ r in 𝓝[<] R,
      r * (r - ‖x‖) / (r + ‖x‖) ^ 2 * W 0 ≤ W x ∧
        W x ≤ r * (r + ‖x‖) / (r - ‖x‖) ^ 2 * W 0 :=
    Filter.Eventually.mono (Ioo_mem_nhdsLT hx_lt) hr_bd
  have hlim_low : Tendsto (fun r : ℝ => r * (r - ‖x‖) / (r + ‖x‖) ^ 2 * W 0) (𝓝[<] R)
      (𝓝 (R * (R - ‖x‖) / (R + ‖x‖) ^ 2 * W 0)) := by
    have hc : ContinuousAt (fun r : ℝ => r * (r - ‖x‖) / (r + ‖x‖) ^ 2 * W 0) R := by
      refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) continuousAt_const
      exact pow_ne_zero 2 (by positivity : R + ‖x‖ ≠ 0)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_upp : Tendsto (fun r : ℝ => r * (r + ‖x‖) / (r - ‖x‖) ^ 2 * W 0) (𝓝[<] R)
      (𝓝 (R * (R + ‖x‖) / (R - ‖x‖) ^ 2 * W 0)) := by
    have hc : ContinuousAt (fun r : ℝ => r * (r + ‖x‖) / (r - ‖x‖) ^ 2 * W 0) R := by
      refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) continuousAt_const
      exact pow_ne_zero 2 (sub_pos.mpr hx_lt).ne'
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨le_of_tendsto hlim_low (hfilt.mono fun _ h => h.1),
    ge_of_tendsto hlim_upp (hfilt.mono fun _ h => h.2)⟩

end HarnackE3Helpers

theorem solution (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (hR : 0 < R)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hV : InnerProductSpace.HarmonicOnNhd V (ball c R))
    (hpos : ∀ x ∈ ball c R, 0 < V x) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ ball c R) :
    R * (R - dist x c) / (R + dist x c) ^ 2 * V c ≤ V x ∧
      V x ≤ R * (R + dist x c) / (R - dist x c) ^ 2 * V c := by
  let W : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => V (y + c)
  have hW : InnerProductSpace.HarmonicOnNhd W (ball 0 R) := by
    intro y hy
    have hyc : y + c ∈ ball c R := by simpa [mem_ball_iff_norm, add_sub_cancel_right] using hy
    have hVy := hV (y + c) hyc
    constructor
    · exact hVy.1.comp y (contDiffAt_id.add contDiffAt_const)
    · have h_lap : ∀ z, Δ W z = Δ V (z + c) := fun z => by
        simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
          W, iteratedFDeriv_comp_add_right]
      have hev : (fun z => Δ V (z + c)) =ᶠ[𝓝 y] 0 :=
        (continuous_add_const c).continuousAt.tendsto.eventually hVy.2
      have hev2 : (fun z => Δ W z) =ᶠ[𝓝 y] fun z => Δ V (z + c) := Filter.Eventually.of_forall h_lap
      exact hev2.trans hev
  have hposW : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R, 0 < W y := fun y hy =>
    hpos (y + c) (by simpa [mem_ball_iff_norm, add_sub_cancel_right] using hy)
  have hxc : x - c ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
    simpa [mem_ball_zero_iff, dist_eq_norm] using hx
  have hres := harnack_E3_zero hR hW hposW hxc
  simpa [W, zero_add, sub_add_cancel, dist_eq_norm] using hres
