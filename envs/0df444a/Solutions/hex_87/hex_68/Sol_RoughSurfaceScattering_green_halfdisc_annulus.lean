-- Prove2me | solution 1 for RoughSurfaceScattering.green_halfdisc_annulus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T15:04:40.338807+00:00
-- url     : https://prove2.me/submissions/c7181684-46b9-4e9d-8b86-3707aad37c73

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_02.hex_c1.Thm_RoughSurfaceScattering_divergence_halfdisc
import Theorems.hex_24.hex_ec.Thm_RoughSurfaceScattering_divergence_annulus

open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



lemma pt10_eq : pt 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma pt01_eq : pt 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma lap_eq (f : R2 → ℂ) (y : R2) :
    Laplacian.laplacian f y =
      fderiv ℝ (fderiv ℝ f) y (pt 1 0) (pt 1 0) + fderiv ℝ (fderiv ℝ f) y (pt 0 1) (pt 0 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, pt10_eq, pt01_eq]

/-- flux density `v ∂_u w - w ∂_u v` -/
noncomputable def Fl (v w : R2 → ℂ) (y u : R2) : ℂ :=
  v y * fderiv ℝ w y u - w y * fderiv ℝ v y u

lemma hasFDerivAt_Fl (O : Set R2) (hO : IsOpen O) (v w : R2 → ℂ) (hv : ContDiffOn ℝ 2 v O)
    (hw : ContDiffOn ℝ 2 w O) (y : R2) (hy : y ∈ O) (u : R2) :
    HasFDerivAt (fun y => Fl v w y u)
      (v y • (fderiv ℝ (fderiv ℝ w) y).flip u + (fderiv ℝ w y u) • fderiv ℝ v y -
        (w y • (fderiv ℝ (fderiv ℝ v) y).flip u + (fderiv ℝ v y u) • fderiv ℝ w y)) y := by
  have hn := hO.mem_nhds hy
  have dv : DifferentiableAt ℝ v y := (hv.differentiableOn (by norm_num) y hy).differentiableAt hn
  have dw : DifferentiableAt ℝ w y := (hw.differentiableOn (by norm_num) y hy).differentiableAt hn
  have ddv : DifferentiableAt ℝ (fderiv ℝ v) y :=
    ((hv.fderiv_of_isOpen hO (m := 1) (by norm_num)).differentiableOn (by norm_num) y hy).differentiableAt hn
  have ddw : DifferentiableAt ℝ (fderiv ℝ w) y :=
    ((hw.fderiv_of_isOpen hO (m := 1) (by norm_num)).differentiableOn (by norm_num) y hy).differentiableAt hn
  have hDw : HasFDerivAt (fun y => fderiv ℝ w y u) ((fderiv ℝ (fderiv ℝ w) y).flip u) y := by
    have := ddw.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
    simpa using this
  have hDv : HasFDerivAt (fun y => fderiv ℝ v y u) ((fderiv ℝ (fderiv ℝ v) y).flip u) y := by
    have := ddv.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
    simpa using this
  exact (dv.hasFDerivAt.mul hDw).sub (dw.hasFDerivAt.mul hDv)

lemma div_Fl_zero (O : Set R2) (hO : IsOpen O) (k : ℝ) (v w : R2 → ℂ) (hv : ContDiffOn ℝ 2 v O)
    (hw : ContDiffOn ℝ 2 w O) (hvH : IsHelmholtzOn O k v) (hwH : IsHelmholtzOn O k w)
    (y : R2) (hy : y ∈ O) :
    fderiv ℝ (fun y => Fl v w y (pt 1 0)) y (pt 1 0) +
      fderiv ℝ (fun y => Fl v w y (pt 0 1)) y (pt 0 1) = 0 := by
  rw [(hasFDerivAt_Fl O hO v w hv hw y hy _).fderiv, (hasFDerivAt_Fl O hO v w hv hw y hy _).fderiv]
  have h1 := hvH y hy
  have h2 := hwH y hy
  rw [lap_eq] at h1 h2
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  linear_combination (v y) * h2 - (w y) * h1

lemma Fl_pt (v w : R2 → ℂ) (y : R2) (a b : ℝ) :
    Fl v w y (pt a b) = a • Fl v w y (pt 1 0) + b • Fl v w y (pt 0 1) := by
  have e : pt a b = a • pt 1 0 + b • pt 0 1 := by ext i; fin_cases i <;> simp [pt]
  simp only [Fl, e, map_add, map_smul, smul_eq_mul, Complex.real_smul]
  ring

lemma Fl_contDiffOn (O : Set R2) (hO : IsOpen O) (v w : R2 → ℂ) (hv : ContDiffOn ℝ 2 v O)
    (hw : ContDiffOn ℝ 2 w O) (u : R2) : ContDiffOn ℝ 1 (fun y => Fl v w y u) O := by
  have h1 := (hw.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply (contDiffOn_const (c := u))
  have h2 := (hv.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply (contDiffOn_const (c := u))
  exact ((hv.of_le (by norm_num)).mul h1).sub ((hw.of_le (by norm_num)).mul h2)

lemma pt_smul'' (ε a b : ℝ) : pt (ε * a) (ε * b) = ε • pt a b := by
  ext i; fin_cases i <;> simp [pt]

lemma norm_pt_cs' (ψ : ℝ) : ‖pt (Real.cos ψ) (Real.sin ψ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [pt, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma norm_circ (x : R2) (r ψ : ℝ) (hr : 0 ≤ r) :
    ‖x + pt (r * Real.cos ψ) (r * Real.sin ψ) - x‖ = r := by
  rw [add_sub_cancel_left, pt_smul'', norm_smul, norm_pt_cs', mul_one, Real.norm_eq_abs,
    abs_of_nonneg hr]

lemma abs_coord_le' (y : R2) (i : Fin 2) : |y i| ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

lemma fderiv_eq_zero_of_eventually_const {f : R2 → ℝ} {y : R2} {c : ℝ}
    (hf : ∀ᶠ z in 𝓝 y, f z = c) : fderiv ℝ f y = 0 := by
  have hf' : f =ᶠ[𝓝 y] fun _ => c := hf
  rw [hf'.fderiv_eq]; simp

lemma fderiv_eq_zero_of_eventually_zero {f : R2 → ℂ} {y : R2}
    (hf : ∀ᶠ z in 𝓝 y, f z = 0) : fderiv ℝ f y = 0 := by
  have hf' : f =ᶠ[𝓝 y] fun _ => (0 : ℂ) := hf
  rw [hf'.fderiv_eq]; simp

theorem solution (k : ℝ) (h : ℝ) (O : Set R2) (hO : IsOpen O)
    (v w : R2 → ℂ) (hv : ContDiffOn ℝ 2 v O) (hw : ContDiffOn ℝ 2 w O)
    (hvH : IsHelmholtzOn O k v) (hwH : IsHelmholtzOn O k w)
    (x : R2) (R ε : ℝ) (hε : 0 < ε) (hεx : ε < h - x 1) (hxR : ‖x - pt 0 h‖ + ε < R)
    (hcl : {y : R2 | ‖y - pt 0 h‖ ≤ R ∧ y 1 ≤ h ∧ ε ≤ ‖y - x‖} ⊆ O) :
    (∫ t in (-R)..R, (v (pt t h) * fderiv ℝ w (pt t h) (pt 0 1) -
        w (pt t h) * fderiv ℝ v (pt t h) (pt 0 1))) +
      (∫ φ in (-Real.pi)..0,
        (v (pt (R * Real.cos φ) (h + R * Real.sin φ)) *
            fderiv ℝ w (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ)) -
          w (pt (R * Real.cos φ) (h + R * Real.sin φ)) *
            fderiv ℝ v (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ))) * R) -
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (v (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) *
            fderiv ℝ w (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) (pt (Real.cos ψ) (Real.sin ψ)) -
          w (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) *
            fderiv ℝ v (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) (pt (Real.cos ψ) (Real.sin ψ))) * ε) =
      0 := by
  set c := pt 0 h with hc
  set d := min (h - x 1) (R - ‖x - c‖) with hd
  have hεd : ε < d := lt_min hεx (by linarith)
  set δ := (d - ε) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hd1 : d ≤ h - x 1 := min_le_left _ _
  have hd2 : d ≤ R - ‖x - c‖ := min_le_right _ _
  have hR : 0 < R := by linarith [norm_nonneg (x - c)]
  let χ : ContDiffBump x := ⟨ε + δ, ε + 2 * δ, by linarith, by linarith⟩
  have χ1 : ∀ y, ‖y - x‖ ≤ ε + δ → χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hy)
  have χ0 : ∀ y, ε + 2 * δ ≤ ‖y - x‖ → χ y = 0 := fun y hy =>
    χ.zero_of_le_dist (by rw [dist_eq_norm]; exact hy)
  have hnc : Continuous (fun y : R2 => ‖y - x‖) := continuous_norm.comp (continuous_id.sub continuous_const)
  have Dχ0 : ∀ y, (‖y - x‖ < ε + δ ∨ ε + 2 * δ < ‖y - x‖) → fderiv ℝ χ y = 0 := by
    intro y hy
    rcases hy with hy | hy
    · apply fderiv_eq_zero_of_eventually_const (c := 1)
      filter_upwards [(isOpen_lt hnc continuous_const).mem_nhds hy] with z hz
      exact χ1 z (le_of_lt hz)
    · apply fderiv_eq_zero_of_eventually_const (c := 0)
      filter_upwards [(isOpen_lt continuous_const hnc).mem_nhds hy] with z hz
      exact χ0 z (le_of_lt hz)
  have hχd : Differentiable ℝ χ := (χ.contDiff (n := 1)).differentiable one_ne_zero
  -- the small ball lies in the open half-disc
  have hball : ∀ y : R2, ‖y - x‖ < d → ‖y - c‖ < R ∧ y 1 < h := by
    intro y hy
    constructor
    · calc ‖y - c‖ = ‖(y - x) + (x - c)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y - x‖ + ‖x - c‖ := norm_add_le _ _
        _ < R := by linarith
    · have := abs_coord_le' (y - x) 1
      have h2 : (y - x) 1 = y 1 - x 1 := rfl
      rw [h2] at this
      linarith [le_abs_self (y 1 - x 1)]
  set e1 : R2 := pt 1 0
  set e2 : R2 := pt 0 1
  set F1 : R2 → ℂ := fun y => Fl v w y e1 with hF1
  set F2 : R2 → ℂ := fun y => Fl v w y e2 with hF2
  have cF1 : ContDiffOn ℝ 1 F1 O := Fl_contDiffOn O hO v w hv hw e1
  have cF2 : ContDiffOn ℝ 1 F2 O := Fl_contDiffOn O hO v w hv hw e2
  have dF : ∀ y ∈ O, ∀ u : R2, HasFDerivAt (fun y => Fl v w y u) (fderiv ℝ (fun y => Fl v w y u) y) y :=
    fun y hy u => (hasFDerivAt_Fl O hO v w hv hw y hy u).differentiableAt.hasFDerivAt
  have hdiv : ∀ y ∈ O, fderiv ℝ F1 y e1 + fderiv ℝ F2 y e2 = 0 := fun y hy =>
    div_Fl_zero O hO k v w hv hw hvH hwH y hy
  set g : R2 → ℂ := fun y => (fderiv ℝ χ y e1) • F1 y + (fderiv ℝ χ y e2) • F2 y with hg
  -- region sets
  set S : Set R2 := {y : R2 | ‖y - c‖ < R ∧ y 1 < h} with hS
  set A : Set R2 := {y : R2 | ε < ‖y - x‖ ∧ ‖y - x‖ < ε + 3 * δ} with hA
  have hAS : A ⊆ S := fun y hy => hball y (by have := hy.2; linarith)
  have hSO : ∀ y ∈ S, ε ≤ ‖y - x‖ → y ∈ O := fun y hy hyx => hcl ⟨hy.1.le, hy.2.le, hyx⟩
  have hgz : ∀ y ∈ S \ A, g y = 0 := by
    intro y hy
    have hD : fderiv ℝ χ y = 0 := by
      apply Dχ0
      by_cases h1 : ε < ‖y - x‖
      · right
        have : ¬ ‖y - x‖ < ε + 3 * δ := fun h2 => hy.2 ⟨h1, h2⟩
        linarith
      · left; linarith
    simp [hg, hD]
  -- field for the half-disc
  set PA : R2 → ℂ := fun y => (1 - χ y) • F1 y with hPA
  set QA : R2 → ℂ := fun y => (1 - χ y) • F2 y with hQA
  have divA : ∀ y ∈ O, fderiv ℝ PA y e1 + fderiv ℝ QA y e2 = -g y := by
    intro y hy
    have hc' := (hasFDerivAt_const (1 : ℝ) y).sub (hχd y).hasFDerivAt
    rw [HasFDerivAt.fderiv (f := PA) (hc'.smul (dF y hy e1)),
      HasFDerivAt.fderiv (f := QA) (hc'.smul (dF y hy e2))]
    have := hdiv y hy
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.zero_apply, zero_sub, hg, Complex.real_smul, Pi.neg_apply,
      ContinuousLinearMap.neg_apply] at this ⊢
    push_cast
    linear_combination ((1 - χ y : ℝ) : ℂ) * this
  have smallA : ∀ y, ‖y - x‖ < ε + δ → PA y = 0 ∧ QA y = 0 := by
    intro y hy
    simp [hPA, hQA, χ1 y hy.le]
  have cPA : ContDiffOn ℝ 1 PA (O ∪ Metric.ball x (ε + δ)) := by
    apply contDiffOn_of_locally_contDiffOn
    intro y hy
    rcases hy with hy | hy
    · refine ⟨O, hO, hy, ?_⟩
      exact ((contDiffOn_const.sub (χ.contDiff (n := 1)).contDiffOn).smul cF1).mono
        Set.inter_subset_right
    · refine ⟨Metric.ball x (ε + δ), Metric.isOpen_ball, hy, ?_⟩
      refine (contDiffOn_const (c := (0 : ℂ))).congr fun z hz => ?_
      have : ‖z - x‖ < ε + δ := by rw [← dist_eq_norm]; exact hz.2
      exact (smallA z this).1
  have cQA : ContDiffOn ℝ 1 QA (O ∪ Metric.ball x (ε + δ)) := by
    apply contDiffOn_of_locally_contDiffOn
    intro y hy
    rcases hy with hy | hy
    · refine ⟨O, hO, hy, ?_⟩
      exact ((contDiffOn_const.sub (χ.contDiff (n := 1)).contDiffOn).smul cF2).mono
        Set.inter_subset_right
    · refine ⟨Metric.ball x (ε + δ), Metric.isOpen_ball, hy, ?_⟩
      refine (contDiffOn_const (c := (0 : ℂ))).congr fun z hz => ?_
      have : ‖z - x‖ < ε + δ := by rw [← dist_eq_norm]; exact hz.2
      exact (smallA z this).2
  have hsubA : {y : R2 | ‖y - pt 0 h‖ ≤ R ∧ y 1 ≤ h} ⊆ O ∪ Metric.ball x (ε + δ) := by
    intro y hy
    by_cases hyx : ε ≤ ‖y - x‖
    · exact Or.inl (hcl ⟨hy.1, hy.2, hyx⟩)
    · right; rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hA := divergence_halfdisc h R hR _ (hO.union Metric.isOpen_ball) hsubA PA QA cPA cQA
  have divA' : ∀ y ∈ S, fderiv ℝ PA y (pt 1 0) + fderiv ℝ QA y (pt 0 1) = -g y := by
    intro y hy
    by_cases hyx : ε + δ ≤ ‖y - x‖
    · exact divA y (hSO y hy (by linarith))
    · push_neg at hyx
      have h1 : fderiv ℝ PA y = 0 := fderiv_eq_zero_of_eventually_zero (by
        filter_upwards [(isOpen_lt hnc continuous_const).mem_nhds hyx] with z hz
        exact (smallA z hz).1)
      have h2 : fderiv ℝ QA y = 0 := fderiv_eq_zero_of_eventually_zero (by
        filter_upwards [(isOpen_lt hnc continuous_const).mem_nhds hyx] with z hz
        exact (smallA z hz).2)
      have hD : fderiv ℝ χ y = 0 := Dχ0 y (Or.inl hyx)
      simp [h1, h2, hg, hD]
  have hSm : MeasurableSet S :=
    show MeasurableSet ({y : R2 | ‖y - c‖ < R} ∩ {y : R2 | y 1 < h}) from
    ((isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous continuous_const)).measurableSet
  rw [setIntegral_congr_fun hSm divA', integral_neg] at hA
  -- boundary values of the half-disc field
  have hline : ∫ t in (-R)..R, QA (pt t h) = ∫ t in (-R)..R, (v (pt t h) * fderiv ℝ w (pt t h) (pt 0 1) -
        w (pt t h) * fderiv ℝ v (pt t h) (pt 0 1)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have : ε + 2 * δ ≤ ‖pt t h - x‖ := by
      have h1 := abs_coord_le' (pt t h - x) 1
      have h2 : (pt t h - x) 1 = h - x 1 := by simp [pt]
      rw [h2, abs_of_pos (by linarith)] at h1
      linarith
    simp [hQA, χ0 _ this, hF2, Fl, e2]
  have harc : ∫ φ in (-Real.pi)..0,
        (Real.cos φ • PA (pt (R * Real.cos φ) (h + R * Real.sin φ)) +
          Real.sin φ • QA (pt (R * Real.cos φ) (h + R * Real.sin φ))) * R =
      ∫ φ in (-Real.pi)..0,
        (v (pt (R * Real.cos φ) (h + R * Real.sin φ)) *
            fderiv ℝ w (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ)) -
          w (pt (R * Real.cos φ) (h + R * Real.sin φ)) *
            fderiv ℝ v (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ))) * R := by
    refine intervalIntegral.integral_congr fun φ _ => ?_
    set y := pt (R * Real.cos φ) (h + R * Real.sin φ)
    have hyc : ‖y - c‖ = R := by
      have : y - c = pt (R * Real.cos φ) (R * Real.sin φ) := by
        ext i; fin_cases i <;> simp [y, c, pt]
      rw [this, pt_smul'', norm_smul, norm_pt_cs', mul_one, Real.norm_eq_abs, abs_of_pos hR]
    have : ε + 2 * δ ≤ ‖y - x‖ := by
      have h1 : ‖y - c‖ ≤ ‖y - x‖ + ‖x - c‖ := by
        calc ‖y - c‖ = ‖(y - x) + (x - c)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith
    simp only [hPA, hQA, χ0 _ this, sub_zero, one_smul, hF1, hF2]
    change _ = Fl v w y (pt (Real.cos φ) (Real.sin φ)) * R
    rw [Fl_pt v w y (Real.cos φ) (Real.sin φ)]
  rw [hline, harc] at hA
  -- field for the annulus
  set PB : R2 → ℂ := fun y => χ y • F1 y with hPB
  set QB : R2 → ℂ := fun y => χ y • F2 y with hQB
  have divB : ∀ y ∈ O, fderiv ℝ PB y e1 + fderiv ℝ QB y e2 = g y := by
    intro y hy
    have hc' := (hχd y).hasFDerivAt
    rw [HasFDerivAt.fderiv (f := PB) (hc'.smul (dF y hy e1)),
      HasFDerivAt.fderiv (f := QB) (hc'.smul (dF y hy e2))]
    have := hdiv y hy
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, hg, Complex.real_smul] at this ⊢
    linear_combination ((χ y : ℝ) : ℂ) * this
  have cPB : ContDiffOn ℝ 1 PB O := (χ.contDiff (n := 1)).contDiffOn.smul cF1
  have cQB : ContDiffOn ℝ 1 QB O := (χ.contDiff (n := 1)).contDiffOn.smul cF2
  have h3d : ε + 3 * δ < d := by rw [hδ]; linarith
  have hsubB : {y : R2 | ε ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ ε + 3 * δ} ⊆ O := by
    intro y hy
    have := hball y (by linarith [hy.2])
    exact hcl ⟨this.1.le, this.2.le, hy.1⟩
  have hB := divergence_annulus x ε (ε + 3 * δ) hε (by linarith) O hO hsubB PB QB cPB cQB
  have houter : ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos ψ • PB (x + pt ((ε + 3 * δ) * Real.cos ψ) ((ε + 3 * δ) * Real.sin ψ)) +
          Real.sin ψ • QB (x + pt ((ε + 3 * δ) * Real.cos ψ) ((ε + 3 * δ) * Real.sin ψ))) *
            (ε + 3 * δ : ℝ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) ?_]
    · simp
    intro ψ _
    have : ε + 2 * δ ≤ ‖x + pt ((ε + 3 * δ) * Real.cos ψ) ((ε + 3 * δ) * Real.sin ψ) - x‖ := by
      rw [norm_circ x _ ψ (by linarith)]; linarith
    simp [hPB, hQB, χ0 _ this]
  have hinner : ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos ψ • PB (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) +
          Real.sin ψ • QB (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ))) * ε =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (v (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) *
            fderiv ℝ w (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) (pt (Real.cos ψ) (Real.sin ψ)) -
          w (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) *
            fderiv ℝ v (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) (pt (Real.cos ψ) (Real.sin ψ))) * ε := by
    refine intervalIntegral.integral_congr fun ψ _ => ?_
    set y := x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)
    have : ‖y - x‖ ≤ ε + δ := by rw [norm_circ x _ ψ hε.le]; linarith
    simp only [hPB, hQB, χ1 _ this, one_smul, hF1, hF2]
    change _ = Fl v w y (pt (Real.cos ψ) (Real.sin ψ)) * ε
    rw [Fl_pt v w y (Real.cos ψ) (Real.sin ψ)]
  rw [houter, hinner] at hB
  have hAm : MeasurableSet A :=
    show MeasurableSet ({y : R2 | ε < ‖y - x‖} ∩ {y : R2 | ‖y - x‖ < ε + 3 * δ}) from
    ((isOpen_lt continuous_const hnc).inter (isOpen_lt hnc continuous_const)).measurableSet
  have divB' : ∀ y ∈ A, fderiv ℝ PB y (pt 1 0) + fderiv ℝ QB y (pt 0 1) = g y := fun y hy =>
    divB y (hSO y (hAS hy) hy.1.le)
  rw [setIntegral_congr_fun hAm divB'] at hB
  have hSA := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) hSm hAS hgz
  linear_combination hA + hB - hSA
