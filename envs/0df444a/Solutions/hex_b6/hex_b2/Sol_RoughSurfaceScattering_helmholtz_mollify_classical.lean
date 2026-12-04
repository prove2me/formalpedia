-- Prove2me | solution 1 for RoughSurfaceScattering.helmholtz_mollify_classical
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T05:29:20.873998+00:00
-- url     : https://prove2.me/submissions/5e15a235-5c72-4e78-8854-b21c43f65552

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Convolution
open RoughSurfaceScattering

namespace HMCF

lemma pt10_eq : pt 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma pt01_eq : pt 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma lap_eq (f : R2 → ℂ) (y : R2) :
    Laplacian.laplacian f y =
      fderiv ℝ (fderiv ℝ f) y (pt 1 0) (pt 1 0) + fderiv ℝ (fderiv ℝ f) y (pt 0 1) (pt 0 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, pt10_eq, pt01_eq]

lemma conv_mul (f g : R2 → ℂ) (x : R2) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) x = ∫ t, f t * g (x - t) := by
  rw [convolution_def]; rfl

end HMCF

set_option maxHeartbeats 1000000 in
open HMCF in
theorem solution (k : ℝ) (U : Set R2) (hU : IsOpen U) (u : R2 → ℂ)
    (hc : ContinuousOn u U)
    (hw : ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) = 0)
    (ρ : ContDiffBump (0 : R2)) :
    ContDiffOn ℝ 2 (fun x => ∫ y, (ρ.normed volume y : ℂ) * u (x - y))
        {x | Metric.closedBall x ρ.rOut ⊆ U} ∧
      IsHelmholtzOn {x | Metric.closedBall x ρ.rOut ⊆ U} k
        (fun x => ∫ y, (ρ.normed volume y : ℂ) * u (x - y)) := by
  set r := ρ.rOut with hr
  have hr0 : 0 < r := ρ.rOut_pos
  set ρc : R2 → ℂ := fun y => (ρ.normed volume y : ℂ) with hρc
  have ρc_cd : ContDiff ℝ (⊤ : ℕ∞) ρc :=
    Complex.ofRealCLM.contDiff.comp (ρ.contDiff_normed (n := (⊤ : ℕ∞)))
  have ρc_zero : ∀ y : R2, r ≤ ‖y‖ → ρc y = 0 := by
    intro y hy
    have : ρ.normed volume y = 0 := by
      rw [← Function.notMem_support, ρ.support_normed_eq, Metric.mem_ball, dist_zero_right]
      exact not_lt.mpr hy
    simp [hρc, this]
  have ρc_hcs : HasCompactSupport ρc :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R2) r) fun y hy => ρc_zero y (by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le)
  set w : R2 → ℂ := fun x => ∫ y, ρc y * u (x - y) with hw_def
  set L := ContinuousLinearMap.mul ℝ ℂ with hL
  -- local representation
  have loc : ∀ x0 : R2, Metric.closedBall x0 r ⊆ U → ∃ δ > 0, ∃ ut : R2 → ℂ,
      LocallyIntegrable ut volume ∧
      (∀ x ∈ Metric.ball x0 δ, w x = (ut ⋆[L, volume] ρc) x) ∧
      (∀ t, ut t ≠ u t → r + δ < ‖t - x0‖) := by
    intro x0 hx0
    obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall x0 r).exists_cthickening_subset_open hU hx0
    rw [cthickening_closedBall hδ.le hr0.le] at hδU
    set K := Metric.closedBall x0 (δ + r)
    refine ⟨δ, hδ, K.indicator u, ?_, ?_, ?_⟩
    · have : Integrable (K.indicator u) := by
        rw [integrable_indicator_iff measurableSet_closedBall]
        exact (hc.mono hδU).integrableOn_compact (isCompact_closedBall _ _)
      exact this.locallyIntegrable
    · intro x hx
      rw [conv_mul, hw_def]
      dsimp only
      rw [← integral_sub_left_eq_self (fun y => ρc y * u (x - y)) volume x]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [sub_sub_cancel]
      by_cases ht : t ∈ K
      · rw [indicator_of_mem ht]; ring
      · rw [indicator_of_notMem ht]
        have : ρc (x - t) = 0 := by
          apply ρc_zero
          rw [Metric.mem_closedBall, not_le, dist_eq_norm] at ht
          rw [Metric.mem_ball, dist_eq_norm] at hx
          have := norm_sub_le_norm_sub_add_norm_sub t x x0
          linarith [norm_sub_rev x t]
        rw [this]; ring
    · intro t ht
      by_contra h
      have hK : t ∈ K := by
        rw [Metric.mem_closedBall, dist_eq_norm]; linarith
      exact ht (indicator_of_mem hK u)
  have ρc_cont : Continuous ρc := ρc_cd.continuous
  have ev0 : ∀ y : R2, r < ‖y‖ → ρc =ᶠ[𝓝 y] fun _ => 0 := by
    intro y hy
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact ρc_zero z hz.le
  have ev1 : ∀ y : R2, r < ‖y‖ → fderiv ℝ ρc =ᶠ[𝓝 y] fun _ => 0 := by
    intro y hy
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    rw [(ev0 z hz).fderiv_eq]; simp
  have d2zero : ∀ y : R2, r < ‖y‖ → fderiv ℝ (fderiv ℝ ρc) y = 0 := by
    intro y hy
    rw [(ev1 y hy).fderiv_eq]; simp
  have lapzero : ∀ y : R2, r < ‖y‖ → Laplacian.laplacian ρc y = 0 := by
    intro y hy
    rw [lap_eq, d2zero y hy]; simp
  have dρ_cd : ContDiff ℝ 1 (fderiv ℝ ρc) :=
    ρc_cd.fderiv_right (m := 1) (by first | exact WithTop.coe_le_coe.mpr le_top | simp | exact le_top)
  have ρc_cd1 : ContDiff ℝ 1 ρc :=
    ρc_cd.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | simp | exact le_top)
  have dρ_hcs : HasCompactSupport (fderiv ℝ ρc) := ρc_hcs.fderiv (𝕜 := ℝ)
  have ddρ_cont : Continuous (fderiv ℝ (fderiv ℝ ρc)) := dρ_cd.continuous_fderiv one_ne_zero
  have ddρ_hcs : HasCompactSupport (fderiv ℝ (fderiv ℝ ρc)) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R2) r) fun y hy => d2zero y (by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy)
  have gi_hcs : ∀ e : R2, HasCompactSupport (fun a => fderiv ℝ (fderiv ℝ ρc) a e) := fun e =>
    HasCompactSupport.intro (isCompact_closedBall (0 : R2) r) fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      simp [d2zero y hy]
  have gii_hcs : ∀ e : R2, HasCompactSupport (fun a => fderiv ℝ (fderiv ℝ ρc) a e e) := fun e =>
    HasCompactSupport.intro (isCompact_closedBall (0 : R2) r) fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      simp [d2zero y hy]
  -- second derivatives of the convolution
  have dd : ∀ ut : R2 → ℂ, LocallyIntegrable ut volume → ∀ x e : R2,
      fderiv ℝ (fderiv ℝ (ut ⋆[L, volume] ρc)) x e e =
        (ut ⋆[L, volume] fun a => fderiv ℝ (fderiv ℝ ρc) a e e) x := by
    intro ut hut x e
    have h1 : fderiv ℝ (ut ⋆[L, volume] ρc) = ut ⋆[L.precompR R2, volume] fderiv ℝ ρc := by
      funext y
      exact (ρc_hcs.hasFDerivAt_convolution_right L hut ρc_cd1 y).fderiv
    rw [h1, (dρ_hcs.hasFDerivAt_convolution_right (L.precompR R2) hut dρ_cd x).fderiv]
    have h3 := convolution_precompR_apply (L.precompR R2) hut ddρ_hcs ddρ_cont x e
    have h4 := convolution_precompR_apply L hut (gi_hcs e) (ddρ_cont.clm_apply continuous_const) x e
    rw [h3]
    exact h4
  -- main local facts
  have main : ∀ x0 : R2, Metric.closedBall x0 r ⊆ U →
      ContDiffAt ℝ 2 w x0 ∧ Laplacian.laplacian w x0 + ((k : ℂ) ^ 2) * w x0 = 0 := by
    intro x0 hx0
    obtain ⟨δ, hδ, ut, hut, heq, hne⟩ := loc x0 hx0
    have hev : w =ᶠ[𝓝 x0] (ut ⋆[L, volume] ρc) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with z hz
      exact heq z hz
    have hWcd : ContDiff ℝ (⊤ : ℕ∞) (ut ⋆[L, volume] ρc) :=
      ρc_hcs.contDiff_convolution_right L hut ρc_cd
    refine ⟨(hWcd.contDiffAt.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | simp | exact le_top)).congr_of_eventuallyEq hev, ?_⟩
    rw [(laplacian_congr_nhds hev).eq_of_nhds, hev.self_of_nhds, lap_eq, dd ut hut, dd ut hut]
    -- the test function
    set φ : R2 → ℂ := fun t => ρc (x0 - t) with hφ
    have hφ1 : ∀ z, HasFDerivAt φ (-(fderiv ℝ ρc (x0 - z))) z := by
      intro z
      have h := ((ρc_cd1.differentiable one_ne_zero) (x0 - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x0 z).sub (hasFDerivAt_id z))
      have e : (fderiv ℝ ρc (x0 - z)).comp ((0 : R2 →L[ℝ] R2) - ContinuousLinearMap.id ℝ R2) =
          -(fderiv ℝ ρc (x0 - z)) := by
        ext v; simp
      rw [e] at h; exact h
    have hfφ : fderiv ℝ φ = fun z => -(fderiv ℝ ρc (x0 - z)) := by
      funext z; exact (hφ1 z).fderiv
    have hφ2 : ∀ z, HasFDerivAt (fun z => -(fderiv ℝ ρc (x0 - z))) (fderiv ℝ (fderiv ℝ ρc) (x0 - z)) z := by
      intro z
      have h := (((dρ_cd.differentiable one_ne_zero) (x0 - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x0 z).sub (hasFDerivAt_id z))).neg
      have e : -(fderiv ℝ (fderiv ℝ ρc) (x0 - z)).comp ((0 : R2 →L[ℝ] R2) - ContinuousLinearMap.id ℝ R2) =
          fderiv ℝ (fderiv ℝ ρc) (x0 - z) := by
        ext v w; simp
      rw [e] at h; exact h
    have lapφ : ∀ z, Laplacian.laplacian φ z = Laplacian.laplacian ρc (x0 - z) := by
      intro z
      rw [lap_eq, lap_eq, hfφ, (hφ2 z).fderiv]
    have φ_zero : ∀ z, z ∉ Metric.closedBall x0 r → φ z = 0 := by
      intro z hz
      rw [Metric.mem_closedBall, not_le, dist_eq_norm, ← norm_neg, neg_sub] at hz
      exact ρc_zero _ hz.le
    have φ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := ρc_cd.comp (contDiff_const.sub contDiff_id)
    have φ_hcs : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall x0 r) φ_zero
    have φ_ts : tsupport φ ⊆ U := by
      refine (closure_minimal ?_ Metric.isClosed_closedBall).trans hx0
      intro z hz
      by_contra h
      exact hz (φ_zero z h)
    have hW := hw φ φ_cd φ_hcs φ_ts
    have i1 := (gii_hcs (pt 1 0)).convolutionExists_right L hut
      (ddρ_cont.clm_apply continuous_const |>.clm_apply continuous_const) x0
    have i2 := (gii_hcs (pt 0 1)).convolutionExists_right L hut
      (ddρ_cont.clm_apply continuous_const |>.clm_apply continuous_const) x0
    have i3 := ρc_hcs.convolutionExists_right L hut ρc_cont x0
    rw [ConvolutionExistsAt] at i1 i2 i3
    rw [conv_mul, conv_mul, conv_mul]
    simp only [hL, ContinuousLinearMap.mul_apply'] at i1 i2 i3
    have i12 : Integrable (fun a : R2 => ut a * fderiv ℝ (fderiv ℝ ρc) (x0 - a) (pt 1 0) (pt 1 0) +
        ut a * fderiv ℝ (fderiv ℝ ρc) (x0 - a) (pt 0 1) (pt 0 1)) := i1.add i2
    have i3' : Integrable (fun a : R2 => (k : ℂ) ^ 2 * (ut a * ρc (x0 - a))) := i3.const_mul _
    rw [← integral_add i1 i2, ← integral_const_mul, ← integral_add i12 i3']
    rw [← hW]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [lapφ t, lap_eq ρc (x0 - t)]
    by_cases ht : ut t = u t
    · rw [ht]; ring
    · have hn := hne t ht
      have hr' : r < ‖x0 - t‖ := by rw [norm_sub_rev]; linarith
      rw [d2zero _ hr', ρc_zero _ hr'.le]
      simp [hφ, ρc_zero _ hr'.le]
  exact ⟨fun x hx => (main x hx).1.contDiffWithinAt, fun x hx => (main x hx).2⟩
