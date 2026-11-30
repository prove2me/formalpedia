-- Prove2me | solution 1 for HunterPDE.Friedrichs.friedrichs_commutator
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:49:14.750517+00:00
-- url     : https://prove2.me/submissions/9269de0e-9e36-4f02-95fb-9f849c795702

import Mathlib
import Definitions.hex_6b.hex_44.Def_HunterPDE_Friedrichs_Mollifier

-- ===== Part A =====

open MeasureTheory Filter Topology Metric Set Function
set_option autoImplicit false
open scoped ContDiff Convolution

noncomputable section
namespace HunterPDE.Friedrichs.FrAux

variable {n m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
set_option hygiene false in
local notation "𝔽" => EuclideanSpace ℝ (Fin m)

lemma finrank_E : Module.finrank ℝ 𝔼 = n := by simp

lemma integral_scaled (g : 𝔼 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, (ε ^ n)⁻¹ * g (ε⁻¹ • x) = ∫ x, g x := by
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume g hε.le, finrank_E,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]

variable {η : 𝔼 → ℝ}

lemma ms_def (ε : ℝ) (x : 𝔼) : mollifierScaled η ε x = (ε ^ n)⁻¹ * η (ε⁻¹ • x) := rfl

lemma ms_contDiff (hη : IsMollifierProfile η) (ε : ℝ) : ContDiff ℝ ∞ (mollifierScaled η ε) := by
  unfold mollifierScaled
  exact contDiff_const.mul (hη.1.comp (contDiff_const_smul _))

lemma ms_continuous (hη : IsMollifierProfile η) (ε : ℝ) : Continuous (mollifierScaled η ε) :=
  (ms_contDiff hη ε).continuous

lemma ms_nonneg (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε) (x : 𝔼) :
    0 ≤ mollifierScaled η ε x :=
  mul_nonneg (by positivity) (hη.2.2.1 _)

lemma ms_integral (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, mollifierScaled η ε x = 1 :=
  (integral_scaled η hε).trans hη.2.2.2.2

lemma exists_R (hη : IsMollifierProfile η) : ∃ R > 0, support η ⊆ ball (0 : 𝔼) R := by
  obtain ⟨R, hR⟩ := hη.2.1.isCompact.isBounded.subset_ball (0 : 𝔼)
  refine ⟨max R 1, by positivity, ?_⟩
  exact (subset_tsupport η).trans (hR.trans (ball_subset_ball (le_max_left _ _)))

lemma ms_support {R ε : ℝ} (hR : support η ⊆ ball (0 : 𝔼) R) (hε : 0 < ε) :
    support (mollifierScaled η ε) ⊆ ball (0 : 𝔼) (R * ε) := by
  intro x hx
  have h1 : ε⁻¹ • x ∈ support η := by
    intro h0
    apply hx
    simp [ms_def, h0]
  have h2 := hR h1
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)] at h2
  rw [mem_ball_zero_iff]
  have := (inv_mul_lt_iff₀ hε).1 h2
  linarith [mul_comm ε R]

lemma ms_hasCompactSupport (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (mollifierScaled η ε) := by
  obtain ⟨R, -, hR⟩ := exists_R hη
  refine HasCompactSupport.intro (isCompact_closedBall (0 : 𝔼) (R * ε)) (fun x hx => ?_)
  by_contra h
  exact hx (ball_subset_closedBall (ms_support hR hε h))

lemma ms_fderiv_bound (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε) (z : 𝔼) :
    ‖z‖ * ‖fderiv ℝ (mollifierScaled η ε) z‖ ≤
      (ε ^ n)⁻¹ * (‖ε⁻¹ • z‖ * ‖fderiv ℝ η (ε⁻¹ • z)‖) := by
  have h1 : HasFDerivAt (fun x : 𝔼 => ε⁻¹ • x) (ε⁻¹ • ContinuousLinearMap.id ℝ 𝔼) z := by
    exact (hasFDerivAt_id z).const_smul ε⁻¹
  have h2 := ((hη.1.differentiable (by simp)).differentiableAt (x := ε⁻¹ • z)).hasFDerivAt.comp z h1
  have h3 := h2.const_mul (ε ^ n)⁻¹
  have hfd : fderiv ℝ (mollifierScaled η ε) z =
      (ε ^ n)⁻¹ • (fderiv ℝ η (ε⁻¹ • z)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ 𝔼) := by
    unfold mollifierScaled
    exact h3.fderiv
  rw [hfd, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
    abs_of_pos (inv_pos.2 hε)]
  have h4 : ‖(fderiv ℝ η (ε⁻¹ • z)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ 𝔼)‖ ≤
      ‖fderiv ℝ η (ε⁻¹ • z)‖ * ε⁻¹ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
    exact (mul_le_of_le_one_right (inv_pos.2 hε).le ContinuousLinearMap.norm_id_le)
  calc ‖z‖ * ((ε ^ n)⁻¹ * ‖(fderiv ℝ η (ε⁻¹ • z)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ 𝔼)‖)
      ≤ ‖z‖ * ((ε ^ n)⁻¹ * (‖fderiv ℝ η (ε⁻¹ • z)‖ * ε⁻¹)) := by gcongr
    _ = (ε ^ n)⁻¹ * (ε⁻¹ * ‖z‖ * ‖fderiv ℝ η (ε⁻¹ • z)‖) := by ring

/-! ### The smoothing operator as a convolution -/

lemma integrable_ms_smul (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε) (x : 𝔼)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : 𝔼 → V} (hW : Continuous W) :
    Integrable (fun y => mollifierScaled η ε (x - y) • W y) := by
  have hc : HasCompactSupport (fun y => mollifierScaled η ε (x - y)) := by
    have := (ms_hasCompactSupport hη hε).comp_homeomorph (Homeomorph.subLeft x)
    exact this
  refine Continuous.integrable_of_hasCompactSupport ?_ (hc.smul_right (f' := W))
  exact ((ms_continuous hη ε).comp (continuous_const.sub continuous_id)).smul hW

lemma Jeps_eq_conv (ε : ℝ) (u : 𝔼 → 𝔽) :
    Jeps η ε u = (mollifierScaled η ε) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
  funext x
  rw [convolution_eq_swap]
  rfl

lemma Jeps_continuous (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε) {w : 𝔼 → 𝔽}
    (hw : Continuous w) : Continuous (Jeps η ε w) := by
  rw [Jeps_eq_conv]
  exact (ms_hasCompactSupport hη hε).continuous_convolution_left _ (ms_continuous hη ε)
    hw.locallyIntegrable

lemma hasFDerivAt_Jeps (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε) {u : 𝔼 → 𝔽}
    (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u) (x : 𝔼) :
    HasFDerivAt (Jeps η ε u)
      ((mollifierScaled η ε ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR 𝔼, volume]
        fderiv ℝ u) x) x := by
  rw [Jeps_eq_conv]
  exact hcu.hasFDerivAt_convolution_right _ (ms_continuous hη ε).locallyIntegrable hu x

lemma pd_Jeps (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε) {u : 𝔼 → 𝔽}
    (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u) (i : Fin n) (x : 𝔼) :
    pd (Jeps η ε u) i x = Jeps η ε (pd u i) x := by
  unfold pd
  rw [(hasFDerivAt_Jeps hη hε hu hcu x).fderiv,
    convolution_precompR_apply _ (ms_continuous hη ε).locallyIntegrable (hcu.fderiv ℝ)
      (hu.continuous_fderiv (by simp)), Jeps_eq_conv]

lemma Jeps_differentiable (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε) {u : 𝔼 → 𝔽}
    (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u) : Differentiable ℝ (Jeps η ε u) :=
  fun x => (hasFDerivAt_Jeps hη hε hu hcu x).differentiableAt

lemma pd_continuous {u : 𝔼 → 𝔽} (hu : ContDiff ℝ 1 u) (i : Fin n) : Continuous (pd u i) :=
  (hu.continuous_fderiv (by simp)).clm_apply continuous_const

lemma pd_hasCompactSupport {u : 𝔼 → 𝔽} (hcu : HasCompactSupport u) (i : Fin n) :
    HasCompactSupport (pd u i) :=
  (hcu.fderiv ℝ).comp_left (g := fun T : 𝔼 →L[ℝ] 𝔽 => T (EuclideanSpace.single i 1)) rfl

end HunterPDE.Friedrichs.FrAux

-- ===== Part B =====

open MeasureTheory Filter Topology Metric Set Function
set_option autoImplicit false
open scoped ContDiff Convolution

noncomputable section
namespace HunterPDE.Friedrichs.FrAux

variable {n m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
set_option hygiene false in
local notation "𝔽" => EuclideanSpace ℝ (Fin m)

/-- The first-order operator with operator-valued coefficients. -/
def Lg (a : Fin n → 𝔼 → (𝔽 →L[ℝ] 𝔽)) (c : 𝔼 → (𝔽 →L[ℝ] 𝔽)) (u : 𝔼 → 𝔽) (x : 𝔼) : 𝔽 :=
  (∑ i, a i x (pd u i x)) + c x (u x)

lemma Lop_eq (A : Fin n → 𝔼 → Matrix (Fin m) (Fin m) ℝ) (C : 𝔼 → Matrix (Fin m) (Fin m) ℝ) :
    Lop A C = Lg (fun i x => Matrix.toEuclideanCLM (𝕜 := ℝ) (A i x))
      (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (C x)) := rfl

variable {η : 𝔼 → ℝ}

lemma Lg_continuous {a : Fin n → 𝔼 → (𝔽 →L[ℝ] 𝔽)} {c : 𝔼 → (𝔽 →L[ℝ] 𝔽)}
    (ha : ∀ i, Continuous (a i)) (hc : Continuous c) {u : 𝔼 → 𝔽} (hu : ContDiff ℝ 1 u) :
    Continuous (Lg a c u) := by
  unfold Lg
  exact (continuous_finsetSum _ fun i _ => (ha i).clm_apply (pd_continuous hu i)).add
    (hc.clm_apply hu.continuous)

/-- The commutator in "difference form". -/
theorem comm_Dform (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε)
    {a : Fin n → 𝔼 → (𝔽 →L[ℝ] 𝔽)} {c : 𝔼 → (𝔽 →L[ℝ] 𝔽)}
    (ha : ∀ i, Continuous (a i)) (hc : Continuous c) {u : 𝔼 → 𝔽} (hu : ContDiff ℝ 1 u)
    (hcu : HasCompactSupport u) (x : 𝔼) :
    Jeps η ε (Lg a c u) x - Lg a c (Jeps η ε u) x =
      (∑ i, ∫ y, mollifierScaled η ε (x - y) • (a i y - a i x) (pd u i y)) +
        ∫ y, mollifierScaled η ε (x - y) • (c y - c x) (u y) := by
  have I1 : ∀ i, Integrable (fun y => mollifierScaled η ε (x - y) • a i y (pd u i y)) :=
    fun i => integrable_ms_smul hη hε x ((ha i).clm_apply (pd_continuous hu i))
  have I2 : ∀ i, Integrable (fun y => mollifierScaled η ε (x - y) • a i x (pd u i y)) :=
    fun i => integrable_ms_smul hη hε x (continuous_const.clm_apply (pd_continuous hu i))
  have I3 : Integrable (fun y => mollifierScaled η ε (x - y) • c y (u y)) :=
    integrable_ms_smul hη hε x (hc.clm_apply hu.continuous)
  have I4 : Integrable (fun y => mollifierScaled η ε (x - y) • c x (u y)) :=
    integrable_ms_smul hη hε x (continuous_const.clm_apply hu.continuous)
  have e1 : Jeps η ε (Lg a c u) x =
      (∑ i, ∫ y, mollifierScaled η ε (x - y) • a i y (pd u i y)) +
        ∫ y, mollifierScaled η ε (x - y) • c y (u y) := by
    unfold Jeps Lg
    simp_rw [smul_add, Finset.smul_sum]
    rw [integral_add (integrable_finsetSum _ fun i _ => I1 i) I3,
      integral_finsetSum _ fun i _ => I1 i]
  have e2 : Lg a c (Jeps η ε u) x =
      (∑ i, ∫ y, mollifierScaled η ε (x - y) • a i x (pd u i y)) +
        ∫ y, mollifierScaled η ε (x - y) • c x (u y) := by
    unfold Lg
    simp_rw [pd_Jeps hη hε hu hcu]
    unfold Jeps
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (a i x).integral_comp_comm (integrable_ms_smul hη hε x (pd_continuous hu i))]
      simp_rw [map_smul]
    · rw [← (c x).integral_comp_comm (integrable_ms_smul hη hε x hu.continuous)]
      simp_rw [map_smul]
  have e3 : ∀ i, ∫ y, mollifierScaled η ε (x - y) • (a i y - a i x) (pd u i y) =
      (∫ y, mollifierScaled η ε (x - y) • a i y (pd u i y)) -
        ∫ y, mollifierScaled η ε (x - y) • a i x (pd u i y) := by
    intro i
    rw [← integral_sub (I1 i) (I2 i)]
    congr 1; ext y
    simp [smul_sub]
  have e4 : ∫ y, mollifierScaled η ε (x - y) • (c y - c x) (u y) =
      (∫ y, mollifierScaled η ε (x - y) • c y (u y)) -
        ∫ y, mollifierScaled η ε (x - y) • c x (u y) := by
    rw [← integral_sub I3 I4]
    congr 1; ext y
    simp [smul_sub]
  rw [e1, e2, e4]
  simp_rw [e3, Finset.sum_sub_distrib]
  abel

lemma hcs_of_support_subset {α β γ : Type*} [TopologicalSpace α] [Zero β] [Zero γ]
    {f : α → β} {g : α → γ} (hf : HasCompactSupport f) (h : ∀ y, f y = 0 → g y = 0) :
    HasCompactSupport g :=
  hf.mono fun y hy hfy => hy (h y hfy)

lemma ms_shift_hcs (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε) (x : 𝔼) :
    HasCompactSupport (fun y => mollifierScaled η ε (x - y)) :=
  (ms_hasCompactSupport hη hε).comp_homeomorph (Homeomorph.subLeft x)

/-- Integration by parts for one term of the difference form. -/
theorem ibp_term (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε)
    {a : 𝔼 → (𝔽 →L[ℝ] 𝔽)} (ha : ContDiff ℝ 1 a) {u : 𝔼 → 𝔽} (hu : ContDiff ℝ 1 u)
    (hcu : HasCompactSupport u) (x v : 𝔼) :
    ∫ y, mollifierScaled η ε (x - y) • (a y - a x) (fderiv ℝ u y v) =
      - ∫ y, (fderiv ℝ (fun y => mollifierScaled η ε (x - y) • (a y - a x)) y v) (u y) := by
  set φ : 𝔼 → (𝔽 →L[ℝ] 𝔽) := fun y => mollifierScaled η ε (x - y) • (a y - a x) with hφdef
  have hφ : ContDiff ℝ 1 φ :=
    (((ms_contDiff hη ε).of_le (by simp)).comp (contDiff_const.sub contDiff_id)).smul
      (ha.sub contDiff_const)
  have hφc : HasCompactSupport φ :=
    hcs_of_support_subset (ms_shift_hcs hη hε x) (fun y hy => by simp only [φ]; rw [hy]; exact zero_smul ℝ (a y - a x))
  have h1 : Integrable (fun y => (ContinuousLinearMap.id ℝ (𝔽 →L[ℝ] 𝔽)) (fderiv ℝ φ y v) (u y)) :=
    Continuous.integrable_of_hasCompactSupport
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).clm_apply hu.continuous)
      (hcs_of_support_subset hcu (fun y hy => by simp [hy]))
  have h2 : Integrable (fun y => (ContinuousLinearMap.id ℝ (𝔽 →L[ℝ] 𝔽)) (φ y) (fderiv ℝ u y v)) :=
    Continuous.integrable_of_hasCompactSupport
      (hφ.continuous.clm_apply ((hu.continuous_fderiv (by simp)).clm_apply continuous_const))
      (hcs_of_support_subset hφc (fun y hy => by simp [hy]))
  have h3 : Integrable (fun y => (ContinuousLinearMap.id ℝ (𝔽 →L[ℝ] 𝔽)) (φ y) (u y)) :=
    Continuous.integrable_of_hasCompactSupport (hφ.continuous.clm_apply hu.continuous)
      (hcs_of_support_subset hcu (fun y hy => by simp [hy]))
  have := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.id ℝ (𝔽 →L[ℝ] 𝔽)) h1 h2 h3
    (fun y _ => (hφ.differentiable (by simp) y)) (fun y _ => hu.differentiable (by simp) y)
  simpa [φ] using this

/-- Bound on the derivative of `y ↦ η_ε(x-y) (a y - a x)`. -/
theorem fderiv_phi_bound (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε)
    {a : 𝔼 → (𝔽 →L[ℝ] 𝔽)} (ha : ContDiff ℝ 1 a) {Ma : ℝ} (hMa : ∀ y, ‖fderiv ℝ a y‖ ≤ Ma)
    (x y : 𝔼) :
    ‖fderiv ℝ (fun y => mollifierScaled η ε (x - y) • (a y - a x)) y‖ ≤
      Ma * mollifierScaled η ε (x - y) +
        Ma * (‖x - y‖ * ‖fderiv ℝ (mollifierScaled η ε) (x - y)‖) := by
  have hd : DifferentiableAt ℝ (mollifierScaled η ε) (x - y) :=
    (ms_contDiff hη ε).differentiable (by simp) _
  have h1 : HasFDerivAt (fun y => mollifierScaled η ε (x - y))
      ((fderiv ℝ (mollifierScaled η ε) (x - y)).comp (-(ContinuousLinearMap.id ℝ 𝔼))) y :=
    hd.hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
  have h2 : HasFDerivAt (fun y => a y - a x) (fderiv ℝ a y) y :=
    ((ha.differentiable (by simp) y).hasFDerivAt).sub_const _
  have h3 := h1.smul h2
  rw [show (fun y => mollifierScaled η ε (x - y) • (a y - a x)) =
    (fun y => mollifierScaled η ε (x - y)) • (fun y => a y - a x) from rfl, h3.fderiv]
  have hlip : ‖a y - a x‖ ≤ Ma * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun z _ => ha.differentiable (by simp) z) (fun z _ => hMa z) convex_univ trivial trivial
  have hms : 0 ≤ mollifierScaled η ε (x - y) := ms_nonneg hη hε _
  refine (norm_add_le (mollifierScaled η ε (x - y) • fderiv ℝ a y) _).trans ?_
  refine (add_le_add (ContinuousLinearMap.opNorm_smul_le (mollifierScaled η ε (x - y)) (fderiv ℝ a y)) le_rfl).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs, abs_of_nonneg hms]
  have hc : ‖(fderiv ℝ (mollifierScaled η ε) (x - y)).comp (-(ContinuousLinearMap.id ℝ 𝔼))‖ ≤
      ‖fderiv ℝ (mollifierScaled η ε) (x - y)‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have : ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
  calc mollifierScaled η ε (x - y) * ‖fderiv ℝ a y‖ +
        ‖(fderiv ℝ (mollifierScaled η ε) (x - y)).comp (-(ContinuousLinearMap.id ℝ 𝔼))‖ *
          ‖a y - a x‖
      ≤ mollifierScaled η ε (x - y) * Ma +
          ‖fderiv ℝ (mollifierScaled η ε) (x - y)‖ * (Ma * ‖y - x‖) := by
        gcongr
        exact hMa y
    _ = _ := by rw [this]; ring

end HunterPDE.Friedrichs.FrAux

-- ===== Part C =====

open MeasureTheory Filter Topology Metric Set Function
set_option autoImplicit false
open scoped ContDiff Convolution

noncomputable section
namespace HunterPDE.Friedrichs.FrAux

variable {n m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
set_option hygiene false in
local notation "𝔽" => EuclideanSpace ℝ (Fin m)

/-- The profile of the dominating kernel. -/
def Gk (Ma Mc : ℝ) (η : 𝔼 → ℝ) (w : 𝔼) : ℝ :=
  ((n : ℝ) * Ma + 2 * Mc) * η w + (n : ℝ) * Ma * (‖w‖ * ‖fderiv ℝ η w‖)

variable {η : 𝔼 → ℝ}

lemma Gk_continuous (hη : IsMollifierProfile η) (Ma Mc : ℝ) : Continuous (Gk Ma Mc η) := by
  unfold Gk
  exact (continuous_const.mul hη.1.continuous).add
    (continuous_const.mul (continuous_norm.mul (hη.1.continuous_fderiv (by simp)).norm))

lemma Gk_hasCompactSupport (hη : IsMollifierProfile η) (Ma Mc : ℝ) :
    HasCompactSupport (Gk Ma Mc η) := by
  refine HasCompactSupport.intro hη.2.1.isCompact (fun w hw => ?_)
  have h1 : η w = 0 := image_eq_zero_of_notMem_tsupport hw
  have h2 : fderiv ℝ η w = 0 := by
    by_contra h
    exact hw (support_fderiv_subset ℝ h)
  simp [Gk, h1, h2]

lemma ms_fderiv_continuous (hη : IsMollifierProfile η) (ε : ℝ) :
    Continuous (fderiv ℝ (mollifierScaled η ε)) :=
  (ms_contDiff hη ε).continuous_fderiv (by simp)

/-- Pointwise kernel bound for the commutator. -/
theorem comm_pointwise (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε)
    {a : Fin n → 𝔼 → (𝔽 →L[ℝ] 𝔽)} {c : 𝔼 → (𝔽 →L[ℝ] 𝔽)}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hc : Continuous c) {Ma Mc : ℝ} (hMa0 : 0 ≤ Ma)
    (hMa : ∀ i y, ‖fderiv ℝ (a i) y‖ ≤ Ma) (hMc : ∀ y, ‖c y‖ ≤ Mc)
    {u : 𝔼 → 𝔽} (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u) (x : 𝔼) :
    ‖Jeps η ε (Lg a c u) x - Lg a c (Jeps η ε u) x‖ ≤
      ∫ y, (ε ^ n)⁻¹ * Gk Ma Mc η (ε⁻¹ • (x - y)) * ‖u y‖ := by
  rw [comm_Dform hη hε (fun i => (ha i).continuous) hc hu hcu x]
  set b : 𝔼 → ℝ := fun y => (Ma * mollifierScaled η ε (x - y) +
    Ma * (‖x - y‖ * ‖fderiv ℝ (mollifierScaled η ε) (x - y)‖)) * ‖u y‖ with hb
  set bc : 𝔼 → ℝ := fun y => mollifierScaled η ε (x - y) * (2 * Mc) * ‖u y‖ with hbc
  have hmsc := ms_continuous hη ε
  have hb_int : Integrable b := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (hcs_of_support_subset hcu (fun y hy => by simp [b, hy]))
    exact ((continuous_const.mul (hmsc.comp (continuous_const.sub continuous_id))).add
      (continuous_const.mul (((continuous_const.sub continuous_id).norm).mul
        ((ms_fderiv_continuous hη ε).comp (continuous_const.sub continuous_id)).norm))).mul
      hu.continuous.norm
  have hbc_int : Integrable bc := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (hcs_of_support_subset hcu (fun y hy => by simp [bc, hy]))
    exact ((hmsc.comp (continuous_const.sub continuous_id)).mul continuous_const).mul
      hu.continuous.norm
  have hterm : ∀ i, ‖∫ y, mollifierScaled η ε (x - y) • (a i y - a i x) (pd u i y)‖ ≤ ∫ y, b y := by
    intro i
    rw [show (∫ y, mollifierScaled η ε (x - y) • (a i y - a i x) (pd u i y)) =
      - ∫ y, (fderiv ℝ (fun y => mollifierScaled η ε (x - y) • (a i y - a i x)) y
        (EuclideanSpace.single i 1)) (u y) from ibp_term hη hε (ha i) hu hcu x _, norm_neg]
    refine norm_integral_le_of_norm_le hb_int (Eventually.of_forall fun y => ?_)
    have h1 := fderiv_phi_bound hη hε (ha i) (hMa i) x y
    calc ‖(fderiv ℝ (fun y => mollifierScaled η ε (x - y) • (a i y - a i x)) y
          (EuclideanSpace.single i 1)) (u y)‖
        ≤ ‖fderiv ℝ (fun y => mollifierScaled η ε (x - y) • (a i y - a i x)) y
          (EuclideanSpace.single i 1)‖ * ‖u y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (fun y => mollifierScaled η ε (x - y) • (a i y - a i x)) y‖ * ‖u y‖ := by
          gcongr
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          simp
      _ ≤ b y := by
          simp only [b]
          gcongr
  have hcterm : ‖∫ y, mollifierScaled η ε (x - y) • (c y - c x) (u y)‖ ≤ ∫ y, bc y := by
    refine norm_integral_le_of_norm_le hbc_int (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ms_nonneg hη hε _)]
    have h1 : ‖(c y - c x) (u y)‖ ≤ (2 * Mc) * ‖u y‖ := by
      refine ((c y - c x).le_opNorm _).trans ?_
      have : ‖c y - c x‖ ≤ 2 * Mc := (norm_sub_le _ _).trans (by linarith [hMc y, hMc x])
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    simp only [bc]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (ms_nonneg hη hε _)
  have hsum : ‖(∑ i, ∫ y, mollifierScaled η ε (x - y) • (a i y - a i x) (pd u i y)) +
      ∫ y, mollifierScaled η ε (x - y) • (c y - c x) (u y)‖ ≤ (n : ℝ) * (∫ y, b y) + ∫ y, bc y := by
    refine le_trans (norm_add_le _ _) ?_
    refine add_le_add ?_ hcterm
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    simp
  refine hsum.trans ?_
  rw [← integral_const_mul, ← integral_add (hb_int.const_mul _) hbc_int]
  refine integral_mono ((hb_int.const_mul _).add hbc_int) ?_ (fun y => ?_)
  · refine Continuous.integrable_of_hasCompactSupport ?_
      (hcs_of_support_subset hcu (fun y hy => by simp [hy]))
    exact (continuous_const.mul ((Gk_continuous hη Ma Mc).comp'
      ((continuous_const (y := ε⁻¹)).smul (continuous_const.sub continuous_id)))).mul
      hu.continuous.norm
  · have h1 := ms_fderiv_bound hη hε (x - y)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [b, bc, Gk]
    simp only [ms_def]
    have hu0 := norm_nonneg (u y)
    have hp : 0 ≤ (ε ^ n)⁻¹ * η (ε⁻¹ • (x - y)) := ms_nonneg hη hε (x - y)
    have hq := mul_le_mul_of_nonneg_left h1 (mul_nonneg hn hMa0)
    nlinarith [mul_le_mul_of_nonneg_right hq hu0]

end HunterPDE.Friedrichs.FrAux

-- ===== Part D =====

open MeasureTheory Filter Topology Metric Set Function
set_option autoImplicit false
open scoped ENNReal

noncomputable section
namespace HunterPDE.Friedrichs.FrAux

variable {n m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
set_option hygiene false in
local notation "𝔽" => EuclideanSpace ℝ (Fin m)

lemma cs_pointwise (G a : 𝔼 → ℝ≥0∞) (hG : Measurable G) (ha : Measurable a) (x : 𝔼) :
    (∫⁻ y, G (x - y) * a y) ^ (2:ℝ) ≤ (∫⁻ y, G y) * ∫⁻ y, G (x - y) * a y ^ (2:ℝ) := by
  have key : ∀ y, G (x - y) * a y =
      (G (x - y)) ^ (1/2:ℝ) * (G (x - y) * a y ^ (2:ℝ)) ^ (1/2:ℝ) := by
    intro y
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have : G (x - y) * (G (x - y) * a y ^ (2:ℝ)) = (G (x - y) * a y) ^ (2:ℝ) := by
      rw [ENNReal.rpow_two, ENNReal.rpow_two]; ring
    rw [this, ← ENNReal.rpow_mul]
    norm_num
  have hm1 : Measurable fun y => G (x - y) := hG.comp (measurable_const.sub measurable_id)
  have hm2 : Measurable fun y => G (x - y) * a y ^ (2:ℝ) := hm1.mul (ha.pow_const _)
  have hH := ENNReal.lintegral_mul_norm_pow_le (μ := volume) hm1.aemeasurable hm2.aemeasurable
    (p := 1/2) (q := 1/2) (by norm_num) (by norm_num) (by norm_num)
  simp_rw [← key] at hH
  have hshift : ∫⁻ y, G (x - y) = ∫⁻ y, G y := lintegral_sub_left_eq_self G x
  rw [hshift] at hH
  calc (∫⁻ y, G (x - y) * a y) ^ (2:ℝ)
      ≤ ((∫⁻ y, G y) ^ (1/2:ℝ) * (∫⁻ y, G (x - y) * a y ^ (2:ℝ)) ^ (1/2:ℝ)) ^ (2:ℝ) :=
        ENNReal.rpow_le_rpow hH (by norm_num)
    _ = (∫⁻ y, G y) * ∫⁻ y, G (x - y) * a y ^ (2:ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

lemma young_core (G a : 𝔼 → ℝ≥0∞) (hG : Measurable G) (ha : Measurable a) :
    ∫⁻ x, (∫⁻ y, G (x - y) * a y) ^ (2:ℝ) ≤ (∫⁻ y, G y) ^ (2:ℝ) * ∫⁻ y, a y ^ (2:ℝ) := by
  calc ∫⁻ x, (∫⁻ y, G (x - y) * a y) ^ (2:ℝ)
      ≤ ∫⁻ x, (∫⁻ y, G y) * ∫⁻ y, G (x - y) * a y ^ (2:ℝ) :=
        lintegral_mono fun x => cs_pointwise G a hG ha x
    _ = (∫⁻ y, G y) * ∫⁻ x, ∫⁻ y, G (x - y) * a y ^ (2:ℝ) := by
        rw [lintegral_const_mul]
        exact Measurable.lintegral_prod_right'
          ((hG.comp measurable_sub).mul ((ha.comp measurable_snd).pow_const _))
    _ = (∫⁻ y, G y) * ∫⁻ y, ∫⁻ x, G (x - y) * a y ^ (2:ℝ) := by
        rw [lintegral_lintegral_swap]
        exact ((hG.comp measurable_sub).mul ((ha.comp measurable_snd).pow_const _)).aemeasurable
    _ = (∫⁻ y, G y) * ∫⁻ y, (∫⁻ x, G x) * a y ^ (2:ℝ) := by
        congr 1
        refine lintegral_congr fun y => ?_
        have hm : Measurable fun x => G (x - y) := hG.comp (measurable_id.sub_const y)
        rw [lintegral_mul_const _ hm,
          lintegral_sub_right_eq_self G y]
    _ = (∫⁻ y, G y) ^ (2:ℝ) * ∫⁻ y, a y ^ (2:ℝ) := by
        rw [lintegral_const_mul _ (ha.pow_const _), ENNReal.rpow_two, sq, mul_assoc]

/-- Young's inequality `‖g ∗ |f|‖₂ ≤ ‖g‖₁ ‖f‖₂` for a nonnegative continuous integrable kernel. -/
theorem young_L2 {g : 𝔼 → ℝ} (hg0 : ∀ z, 0 ≤ g z) (hgc : Continuous g) (hgi : Integrable g)
    {f : 𝔼 → 𝔽} (hf : Continuous f) :
    eLpNorm (fun x => ∫ y, g (x - y) * ‖f y‖) 2 volume ≤
      ENNReal.ofReal (∫ z, g z) * eLpNorm f 2 volume := by
  set G : 𝔼 → ℝ≥0∞ := fun z => ‖g z‖ₑ
  set a : 𝔼 → ℝ≥0∞ := fun y => ‖f y‖ₑ
  have hG : Measurable G := hgc.measurable.enorm
  have ha : Measurable a := hf.measurable.enorm
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), h2]
  have hpt : ∀ x, ‖∫ y, g (x - y) * ‖f y‖‖ₑ ≤ ∫⁻ y, G (x - y) * a y := by
    intro x
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun y => ?_
    simp [G, a, enorm_mul]
  have hGint : ∫⁻ y, G y = ENNReal.ofReal (∫ z, g z) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
    refine lintegral_congr fun z => ?_
    simp [G, Real.enorm_of_nonneg (hg0 z)]
  calc (∫⁻ x, ‖∫ y, g (x - y) * ‖f y‖‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ))
      ≤ (∫⁻ x, (∫⁻ y, G (x - y) * a y) ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by
        gcongr with x
        exact hpt x
    _ ≤ ((∫⁻ y, G y) ^ (2:ℝ) * ∫⁻ y, a y ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by
        gcongr
        exact young_core G a hG ha
    _ = ENNReal.ofReal (∫ z, g z) * (∫⁻ y, ‖f y‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, hGint]
        norm_num
        rfl

end HunterPDE.Friedrichs.FrAux

-- ===== Part E =====

open MeasureTheory Filter Topology Metric Set Function
set_option autoImplicit false
open scoped ContDiff Convolution ENNReal

noncomputable section
namespace HunterPDE.Friedrichs.FrAux

variable {n m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
set_option hygiene false in
local notation "𝔽" => EuclideanSpace ℝ (Fin m)

/-- The commutator with operator-valued coefficients. -/
def commG (η : 𝔼 → ℝ) (ε : ℝ) (a : Fin n → 𝔼 → (𝔽 →L[ℝ] 𝔽)) (c : 𝔼 → (𝔽 →L[ℝ] 𝔽))
    (u : 𝔼 → 𝔽) (x : 𝔼) : 𝔽 :=
  Jeps η ε (Lg a c u) x - Lg a c (Jeps η ε u) x

variable {η : 𝔼 → ℝ} {a : Fin n → 𝔼 → (𝔽 →L[ℝ] 𝔽)} {c : 𝔼 → (𝔽 →L[ℝ] 𝔽)}

lemma Gk_nonneg (hη : IsMollifierProfile η) {Ma Mc : ℝ} (hMa0 : 0 ≤ Ma) (hMc0 : 0 ≤ Mc)
    (w : 𝔼) : 0 ≤ Gk Ma Mc η w := by
  unfold Gk
  have := hη.2.2.1 w
  positivity

theorem commG_L2 (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hc : Continuous c) {Ma Mc : ℝ} (hMa0 : 0 ≤ Ma)
    (hMc0 : 0 ≤ Mc) (hMa : ∀ i y, ‖fderiv ℝ (a i) y‖ ≤ Ma) (hMc : ∀ y, ‖c y‖ ≤ Mc)
    {u : 𝔼 → 𝔽} (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u) :
    eLpNorm (commG η ε a c u) 2 volume ≤
      ENNReal.ofReal (∫ w, Gk Ma Mc η w) * eLpNorm u 2 volume := by
  set g : 𝔼 → ℝ := fun z => (ε ^ n)⁻¹ * Gk Ma Mc η (ε⁻¹ • z) with hgdef
  have hg0 : ∀ z, 0 ≤ g z := fun z => mul_nonneg (by positivity) (Gk_nonneg hη hMa0 hMc0 _)
  have hgc : Continuous g := continuous_const.mul ((Gk_continuous hη Ma Mc).comp'
    ((continuous_const (y := ε⁻¹)).smul continuous_id))
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport
    (hcs_of_support_subset ((Gk_hasCompactSupport hη Ma Mc).comp_smul (inv_ne_zero hε.ne'))
      (fun z hz => by simp only [g]; rw [hz, mul_zero]))
  have hint : ∫ z, g z = ∫ w, Gk Ma Mc η w := integral_scaled _ hε
  calc eLpNorm (commG η ε a c u) 2 volume
      ≤ eLpNorm (fun x => ∫ y, g (x - y) * ‖u y‖) 2 volume :=
        eLpNorm_mono_real (fun x => comm_pointwise hη hε ha hc hMa0 hMa hMc hu hcu x)
    _ ≤ _ := by rw [← hint]; exact young_L2 hg0 hgc hgi hu.continuous

theorem commG_continuous (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ i, Continuous (a i)) (hc : Continuous c) {u : 𝔼 → 𝔽} (hu : ContDiff ℝ 1 u)
    (hcu : HasCompactSupport u) : Continuous (commG η ε a c u) := by
  have h1 : Continuous (Jeps η ε (Lg a c u)) := Jeps_continuous hη hε (Lg_continuous ha hc hu)
  have h2 : Lg a c (Jeps η ε u) =
      fun x => (∑ i, a i x (Jeps η ε (pd u i) x)) + c x (Jeps η ε u x) := by
    funext x
    unfold Lg
    simp_rw [pd_Jeps hη hε hu hcu]
  have h3 : Continuous (Lg a c (Jeps η ε u)) := by
    rw [h2]
    exact (continuous_finsetSum _ fun i _ =>
      (ha i).clm_apply (Jeps_continuous hη hε (pd_continuous hu i))).add
      (hc.clm_apply (Jeps_continuous hη hε hu.continuous))
  unfold commG
  exact h1.sub h3

theorem exists_bounds (ha : ∀ i, ContDiff ℝ 1 (a i) ∧ HasCompactSupport (a i))
    (hc : Continuous c ∧ HasCompactSupport c) :
    ∃ Ma Mc : ℝ, 0 ≤ Ma ∧ 0 ≤ Mc ∧ (∀ i y, ‖fderiv ℝ (a i) y‖ ≤ Ma) ∧ ∀ y, ‖c y‖ ≤ Mc := by
  have : ∀ i, ∃ C : ℝ, ∀ y, ‖fderiv ℝ (a i) y‖ ≤ C := fun i =>
    HasCompactSupport.exists_bound_of_continuous (E := 𝔼 →L[ℝ] 𝔽 →L[ℝ] 𝔽)
      ((ha i).2.fderiv ℝ) ((ha i).1.continuous_fderiv (by simp))
  choose C hC using this
  obtain ⟨D, hD⟩ := HasCompactSupport.exists_bound_of_continuous (E := 𝔽 →L[ℝ] 𝔽) hc.2 hc.1
  refine ⟨∑ i, |C i|, |D|, Finset.sum_nonneg (fun i _ => abs_nonneg _), abs_nonneg _,
    fun i y => ?_, fun y => (hD y).trans (le_abs_self _)⟩
  exact (hC i y).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))

theorem commG_memLp (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ i, ContDiff ℝ 1 (a i) ∧ HasCompactSupport (a i))
    (hc : Continuous c ∧ HasCompactSupport c) {u : 𝔼 → 𝔽} (hu : ContDiff ℝ 1 u)
    (hcu : HasCompactSupport u) : MemLp (commG η ε a c u) 2 volume := by
  obtain ⟨Ma, Mc, hMa0, hMc0, hMa, hMc⟩ := exists_bounds ha hc
  refine ⟨(commG_continuous hη hε (fun i => (ha i).1.continuous) hc.1 hu hcu).aestronglyMeasurable,
    lt_of_le_of_lt (commG_L2 hη hε (fun i => (ha i).1) hc.1 hMa0 hMc0 hMa hMc hu hcu) ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hu.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hcu).eLpNorm_lt_top

lemma pd_add {u v : 𝔼 → 𝔽} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (i : Fin n)
    (y : 𝔼) : pd (u + v) i y = pd u i y + pd v i y := by
  unfold pd
  rw [fderiv_add (hu y) (hv y)]
  rfl

lemma pd_smul {u : 𝔼 → 𝔽} (hu : Differentiable ℝ u) (r : ℝ) (i : Fin n) (y : 𝔼) :
    pd (r • u) i y = r • pd u i y := by
  unfold pd
  rw [fderiv_const_smul (hu y)]
  rfl

theorem commG_add (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ i, Continuous (a i)) (hc : Continuous c) {u v : 𝔼 → 𝔽} (hu : ContDiff ℝ 1 u)
    (hcu : HasCompactSupport u) (hv : ContDiff ℝ 1 v) (hcv : HasCompactSupport v) (x : 𝔼) :
    commG η ε a c (u + v) x = commG η ε a c u x + commG η ε a c v x := by
  unfold commG
  rw [comm_Dform (u := u + v) hη hε ha hc (hu.add hv) (hcu.add hcv), comm_Dform hη hε ha hc hu hcu,
    comm_Dform hη hε ha hc hv hcv]
  have hdu := hu.differentiable (by simp)
  have hdv := hv.differentiable (by simp)
  simp_rw [pd_add hdu hdv, Pi.add_apply, map_add, smul_add]
  have hA : ∀ i, ∫ y, (mollifierScaled η ε (x - y) • (a i y - a i x) (pd u i y) +
      mollifierScaled η ε (x - y) • (a i y - a i x) (pd v i y)) =
      (∫ y, mollifierScaled η ε (x - y) • (a i y - a i x) (pd u i y)) +
        ∫ y, mollifierScaled η ε (x - y) • (a i y - a i x) (pd v i y) := fun i =>
    integral_add
      (integrable_ms_smul hη hε x (((ha i).sub continuous_const).clm_apply (pd_continuous hu i)))
      (integrable_ms_smul hη hε x (((ha i).sub continuous_const).clm_apply (pd_continuous hv i)))
  have hC : ∫ y, (mollifierScaled η ε (x - y) • (c y - c x) (u y) +
      mollifierScaled η ε (x - y) • (c y - c x) (v y)) =
      (∫ y, mollifierScaled η ε (x - y) • (c y - c x) (u y)) +
        ∫ y, mollifierScaled η ε (x - y) • (c y - c x) (v y) :=
    integral_add (integrable_ms_smul hη hε x ((hc.sub continuous_const).clm_apply hu.continuous))
      (integrable_ms_smul hη hε x ((hc.sub continuous_const).clm_apply hv.continuous))
  rw [hC]
  simp_rw [hA, Finset.sum_add_distrib]
  abel

theorem commG_smul (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ i, Continuous (a i)) (hc : Continuous c) {u : 𝔼 → 𝔽} (hu : ContDiff ℝ 1 u)
    (hcu : HasCompactSupport u) (r : ℝ) (x : 𝔼) :
    commG η ε a c (r • u) x = r • commG η ε a c u x := by
  unfold commG
  have hcru : HasCompactSupport (r • u) := hcs_of_support_subset hcu (fun y hy => by simp [hy])
  rw [comm_Dform (u := r • u) hη hε ha hc (hu.const_smul r) hcru, comm_Dform hη hε ha hc hu hcu]
  have hdu := hu.differentiable (by simp)
  simp_rw [pd_smul hdu, Pi.smul_apply, map_smul]
  have key : ∀ W : 𝔼 → 𝔽, ∫ y, mollifierScaled η ε (x - y) • (r • W y) =
      r • ∫ y, mollifierScaled η ε (x - y) • W y := by
    intro W
    rw [← integral_smul]
    congr 1; funext y
    exact smul_comm (mollifierScaled η ε (x - y)) r (W y)
  simp_rw [key, ← Finset.smul_sum, ← smul_add]

end HunterPDE.Friedrichs.FrAux

-- ===== Part E2 =====

open MeasureTheory Filter Topology Metric Set Function
set_option autoImplicit false
open scoped ContDiff Convolution ENNReal

noncomputable section
namespace HunterPDE.Friedrichs.FrAux

variable {n m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
set_option hygiene false in
local notation "𝔽" => EuclideanSpace ℝ (Fin m)

variable {η : 𝔼 → ℝ} {a : Fin n → 𝔼 → (𝔽 →L[ℝ] 𝔽)} {c : 𝔼 → (𝔽 →L[ℝ] 𝔽)}

lemma norm_int_ms_le (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε) (x : 𝔼) {C : ℝ}
    {F : 𝔼 → 𝔽} (hF : ∀ y, ‖F y‖ ≤ mollifierScaled η ε (x - y) * C) : ‖∫ y, F y‖ ≤ C := by
  have hi : Integrable (fun y => mollifierScaled η ε (x - y) * C) :=
    (integrable_ms_smul hη hε x (W := fun _ => C) continuous_const)
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall hF)).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_sub_left_eq_self (mollifierScaled η ε) volume x,
    ms_integral hη hε, one_mul]

lemma ms_ne_zero_dist {R ε : ℝ} (hR : support η ⊆ ball (0 : 𝔼) R) (hε : 0 < ε) {x y : 𝔼}
    (h : mollifierScaled η ε (x - y) ≠ 0) : ‖x - y‖ < R * ε := by
  have := ms_support hR hε h
  rwa [mem_ball_zero_iff] at this

lemma pd_eq_zero_of_notMem {u : 𝔼 → 𝔽} {y : 𝔼} (hy : y ∉ tsupport u) (i : Fin n) :
    pd u i y = 0 := by
  have : fderiv ℝ u y = 0 := by
    by_contra h
    exact hy (support_fderiv_subset ℝ h)
  simp [pd, this]

theorem commG_tendsto (hη : IsMollifierProfile η) (ha : ∀ i, ContDiff ℝ 1 (a i))
    (hc : Continuous c) (hcc : HasCompactSupport c) {Ma : ℝ} (hMa0 : 0 ≤ Ma)
    (hMa : ∀ i y, ‖fderiv ℝ (a i) y‖ ≤ Ma) {u : 𝔼 → 𝔽} (hu : ContDiff ℝ 1 u)
    (hcu : HasCompactSupport u) :
    ∀ τ > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ), eLpNorm (commG η ε a c u) 2 volume ≤ ENNReal.ofReal τ := by
  intro τ hτ
  obtain ⟨R, hR0, hR⟩ := exists_R hη
  obtain ⟨Ru, hRu⟩ := hcu.isCompact.isBounded.subset_closedBall (0 : 𝔼)
  obtain ⟨Su, hSu⟩ := hcu.exists_bound_of_continuous hu.continuous
  obtain ⟨D, hD⟩ := HasCompactSupport.exists_bound_of_continuous (E := 𝔼 →L[ℝ] 𝔽)
    (hcu.fderiv ℝ) (hu.continuous_fderiv (by simp))
  have hSu0 : 0 ≤ Su := (norm_nonneg _).trans (hSu 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hSd : ∀ i y, ‖pd u i y‖ ≤ D := by
    intro i y
    refine ((fderiv ℝ u y).le_opNorm _).trans ?_
    simpa using hD y
  set K : Set 𝔼 := closedBall 0 (Ru + R) with hK
  set W : ℝ := (volume K ^ (1 / (2:ℝ))).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hVfin : volume K ^ (1 / (2:ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  set δ : ℝ := τ / (W + 1) with hδ
  have hδ0 : 0 < δ := div_pos hτ (by linarith)
  set δc : ℝ := δ / (2 * (Su + 1)) with hδc
  have hδc0 : 0 < δc := div_pos hδ0 (by linarith)
  obtain ⟨r, hr0, hr⟩ := Metric.uniformContinuous_iff.1
    (hcc.uniformContinuous_of_continuous hc) δc hδc0
  set ρ : ℝ := min 1 (min (r / R) (δ / (2 * ((n : ℝ) * Ma * R * D + 1)))) with hρ
  have hND : 0 ≤ (n : ℝ) * Ma * R * D := by positivity
  have hρ0 : 0 < ρ := lt_min one_pos (lt_min (div_pos hr0 hR0) (div_pos hδ0 (by linarith)))
  filter_upwards [Ioo_mem_nhdsGT hρ0] with ε ⟨hε, hερ⟩
  have hε1 : ε ≤ 1 := hερ.le.trans (min_le_left _ _)
  have hεr : R * ε < r := by
    have : ε < r / R := hερ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rwa [lt_div_iff₀ hR0, mul_comm] at this
  have hεd : (n : ℝ) * Ma * R * D * ε ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * ((n : ℝ) * Ma * R * D + 1)) :=
      hερ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith
  -- pointwise bound
  have hpt : ∀ x, ‖commG η ε a c u x‖ ≤ K.indicator (fun _ => δ) x := by
    intro x
    unfold commG
    rw [comm_Dform hη hε (fun i => (ha i).continuous) hc hu hcu x]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have hA : ∀ i, ‖∫ y, mollifierScaled η ε (x - y) • (a i y - a i x) (pd u i y)‖ ≤
          Ma * (R * ε) * D := by
        intro i
        refine norm_int_ms_le hη hε x (fun y => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ms_nonneg hη hε _)]
        by_cases h0 : mollifierScaled η ε (x - y) = 0
        · rw [h0]; simp
        refine mul_le_mul_of_nonneg_left ?_ (ms_nonneg hη hε _)
        have hxy := ms_ne_zero_dist hR hε h0
        have hlip : ‖a i y - a i x‖ ≤ Ma * ‖y - x‖ :=
          Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
            (fun z _ => (ha i).differentiable (by simp) z) (fun z _ => hMa i z) convex_univ
            trivial trivial
        rw [norm_sub_rev y x] at hlip
        refine ((a i y - a i x).le_opNorm _).trans ?_
        exact mul_le_mul (hlip.trans (mul_le_mul_of_nonneg_left hxy.le hMa0)) (hSd i y)
          (norm_nonneg _) (by positivity)
      have hC : ‖∫ y, mollifierScaled η ε (x - y) • (c y - c x) (u y)‖ ≤ δc * Su := by
        refine norm_int_ms_le hη hε x (fun y => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ms_nonneg hη hε _)]
        by_cases h0 : mollifierScaled η ε (x - y) = 0
        · rw [h0]; simp
        refine mul_le_mul_of_nonneg_left ?_ (ms_nonneg hη hε _)
        have hxy := ms_ne_zero_dist hR hε h0
        have hcd : ‖c y - c x‖ ≤ δc := by
          have := hr (a := y) (b := x) (by rw [dist_eq_norm, norm_sub_rev]; linarith)
          rw [dist_eq_norm] at this
          exact this.le
        exact ((c y - c x).le_opNorm _).trans (mul_le_mul hcd (hSu y) (norm_nonneg _) hδc0.le)
      calc ‖(∑ i, ∫ y, mollifierScaled η ε (x - y) • (a i y - a i x) (pd u i y)) +
            ∫ y, mollifierScaled η ε (x - y) • (c y - c x) (u y)‖
          ≤ (∑ i, ‖∫ y, mollifierScaled η ε (x - y) • (a i y - a i x) (pd u i y)‖) +
              ‖∫ y, mollifierScaled η ε (x - y) • (c y - c x) (u y)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
        _ ≤ (∑ _i : Fin n, Ma * (R * ε) * D) + δc * Su :=
            add_le_add (Finset.sum_le_sum fun i _ => hA i) hC
        _ ≤ δ / 2 + δ / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            refine add_le_add (by nlinarith) ?_
            rw [hδc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
        _ = δ := by ring
    · rw [indicator_of_notMem hx]
      have hz : ∀ y, mollifierScaled η ε (x - y) ≠ 0 → y ∉ tsupport u := by
        intro y h0 hy
        apply hx
        have h1 := ms_ne_zero_dist hR hε h0
        have h2 := hRu hy
        rw [mem_closedBall_zero_iff] at h2
        rw [hK, mem_closedBall_zero_iff]
        calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ R * ε + Ru := by linarith
          _ ≤ Ru + R := by nlinarith
      have hA : ∀ i, ∫ y, mollifierScaled η ε (x - y) • (a i y - a i x) (pd u i y) = 0 := by
        intro i
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        by_cases h0 : mollifierScaled η ε (x - y) = 0
        · simp [h0]
        · simp [pd_eq_zero_of_notMem (hz y h0) i]
      have hC : ∫ y, mollifierScaled η ε (x - y) • (c y - c x) (u y) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        by_cases h0 : mollifierScaled η ε (x - y) = 0
        · simp [h0]
        · simp [image_eq_zero_of_notMem_tsupport (hz y h0)]
      rw [Finset.sum_eq_zero (fun i _ => hA i), hC, add_zero, norm_zero]
  calc eLpNorm (commG η ε a c u) 2 volume ≤ eLpNorm (K.indicator fun _ => δ) 2 volume :=
        eLpNorm_mono_real hpt
    _ = ‖δ‖ₑ * volume K ^ (1 / (2:ℝ)) := by
        rw [eLpNorm_indicator_const measurableSet_closedBall (by norm_num) (by norm_num)]
        norm_num
        rfl
    _ ≤ ENNReal.ofReal δ * ENNReal.ofReal (W + 1) := by
        rw [Real.enorm_of_nonneg hδ0.le]
        gcongr
        rw [hW, ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hVfin]
        exact le_self_add
    _ = ENNReal.ofReal τ := by
        rw [← ENNReal.ofReal_mul hδ0.le, hδ, div_mul_cancel₀ _ (by linarith)]

end HunterPDE.Friedrichs.FrAux

-- ===== Part F =====

open MeasureTheory Filter Topology Metric Set Function
set_option autoImplicit false
open scoped ContDiff Convolution ENNReal

noncomputable section
namespace HunterPDE.Friedrichs.FrAux

variable {n m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
set_option hygiene false in
local notation "𝔽" => EuclideanSpace ℝ (Fin m)

lemma toEuclideanCLM_eq_sum (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M =
      ∑ j, ∑ k, M j k • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single j k 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

lemma contDiff_toEuclideanCLM {M : 𝔼 → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ j k, ContDiff ℝ 1 (fun x => M x j k)) :
    ContDiff ℝ 1 (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (M x)) := by
  rw [show (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (M x)) = fun x => ∑ j, ∑ k,
    M x j k • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single j k 1) from
    funext fun x => toEuclideanCLM_eq_sum (M x)]
  exact ContDiff.sum fun j _ => ContDiff.sum fun k _ => (hM j k).smul contDiff_const

lemma continuous_toEuclideanCLM {M : 𝔼 → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ j k, Continuous (fun x => M x j k)) :
    Continuous (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (M x)) := by
  rw [show (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (M x)) = fun x => ∑ j, ∑ k,
    M x j k • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single j k 1) from
    funext fun x => toEuclideanCLM_eq_sum (M x)]
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
    (hM j k).smul continuous_const

lemma hcs_toEuclideanCLM {M : 𝔼 → Matrix (Fin m) (Fin m) ℝ} (hM : HasCompactSupport M) :
    HasCompactSupport (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (M x)) :=
  hM.comp_left (g := fun N => Matrix.toEuclideanCLM (𝕜 := ℝ) N) (map_zero _)

/-- The submodule of `C¹` compactly supported functions. -/
def Cc1 (n m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) where
  carrier := {u | ContDiff ℝ 1 u ∧ HasCompactSupport u}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' := fun r u hu =>
    ⟨hu.1.const_smul r, hcs_of_support_subset hu.2 (fun y hy => by simp [hy])⟩

lemma Cc1_memLp (u : Cc1 n m) : MemLp (u : 𝔼 → 𝔽) 2 volume :=
  u.2.1.continuous.memLp_of_hasCompactSupport u.2.2

/-- The inclusion `C¹_c → L²`. -/
def toL2 : Cc1 n m →ₗ[ℝ] Lp 𝔽 2 (volume : Measure 𝔼) where
  toFun u := (Cc1_memLp u).toLp u
  map_add' u v := MemLp.toLp_add (Cc1_memLp u) (Cc1_memLp v)
  map_smul' r u := MemLp.toLp_const_smul r (Cc1_memLp u)

variable {η : 𝔼 → ℝ} {a : Fin n → 𝔼 → (𝔽 →L[ℝ] 𝔽)} {c : 𝔼 → (𝔽 →L[ℝ] 𝔽)}

/-- The commutator as a linear map `C¹_c → L²`. -/
def commOp (hη : IsMollifierProfile η) {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ i, ContDiff ℝ 1 (a i) ∧ HasCompactSupport (a i))
    (hc : Continuous c ∧ HasCompactSupport c) : Cc1 n m →ₗ[ℝ] Lp 𝔽 2 (volume : Measure 𝔼) where
  toFun u := (commG_memLp hη hε ha hc u.2.1 u.2.2).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x =>
      commG_add hη hε (fun i => (ha i).1.continuous) hc.1 u.2.1 u.2.2 v.2.1 v.2.2 x)
  map_smul' r u := by
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x =>
      commG_smul hη hε (fun i => (ha i).1.continuous) hc.1 u.2.1 u.2.2 r x)

lemma denseRange_toL2 : DenseRange (toL2 (n := n) (m := m)) := by
  refine Dense.mono ?_ (Lp.dense_hasCompactSupport_contDiff (E := 𝔼) (F := 𝔽)
    (μ := volume) (p := 2) (by norm_num))
  rintro f ⟨g, hfg, hg1, hg2⟩
  let v : Cc1 n m := ⟨g, hg2.of_le (by exact_mod_cast le_top), hg1⟩
  exact ⟨v, Lp.ext ((MemLp.coeFn_toLp (Cc1_memLp v)).trans hfg.symm)⟩

end HunterPDE.Friedrichs.FrAux

-- ===== Part G =====

open MeasureTheory Filter Topology Metric Set Function
set_option autoImplicit false
open scoped ContDiff Convolution ENNReal

noncomputable section
namespace HunterPDE.Friedrichs.FrAux

theorem main {n m : ℕ} (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (hη : IsMollifierProfile η)
    (A : Fin n → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (C : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i, (∀ j k, ContDiff ℝ 1 (fun x => A i x j k)) ∧ HasCompactSupport (A i))
    (hC : (∀ j k, Continuous (fun x => C x j k)) ∧ HasCompactSupport C) :
    ∃ T : ℝ → (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      (∀ ε : ℝ, 0 < ε → ∀ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        ∀ hu : MemLp u 2 volume, ContDiff ℝ 1 u → HasCompactSupport u →
          (T ε (hu.toLp u) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
            =ᵐ[volume] commutator η ε A C u) ∧
      (∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ‖T ε‖ ≤ K) ∧
      (∀ u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        Tendsto (fun ε => T ε u) (𝓝[>] 0) (𝓝 0)) := by
  set a : Fin n → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    fun i x => Matrix.toEuclideanCLM (𝕜 := ℝ) (A i x) with hadef
  set c : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (C x) with hcdef
  have ha : ∀ i, ContDiff ℝ 1 (a i) ∧ HasCompactSupport (a i) := fun i =>
    ⟨contDiff_toEuclideanCLM (hA i).1, hcs_toEuclideanCLM (hA i).2⟩
  have hc : Continuous c ∧ HasCompactSupport c :=
    ⟨continuous_toEuclideanCLM hC.1, hcs_toEuclideanCLM hC.2⟩
  have hcomm : ∀ ε u, commutator η ε A C u = commG η ε a c u := fun _ _ => rfl
  obtain ⟨Ma, Mc, hMa0, hMc0, hMa, hMc⟩ := exists_bounds ha hc
  set K : ℝ := ∫ w, Gk Ma Mc η w with hKdef
  have hK0 : 0 ≤ K := integral_nonneg (Gk_nonneg hη hMa0 hMc0)
  have hdense := denseRange_toL2 (n := n) (m := m)
  have hbound : ∀ ε (hε : 0 < ε) (u : Cc1 n m),
      ‖commOp hη hε ha hc u‖ ≤ K * ‖toL2 u‖ := by
    intro ε hε u
    change ‖(commG_memLp hη hε ha hc u.2.1 u.2.2).toLp _‖ ≤ K * ‖(Cc1_memLp u).toLp _‖
    rw [Lp.norm_toLp, Lp.norm_toLp]
    have h1 := commG_L2 hη hε (fun i => (ha i).1) hc.1 hMa0 hMc0 hMa hMc u.2.1 u.2.2
    have hfin : ENNReal.ofReal K * eLpNorm (u : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin m)) 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Cc1_memLp u).eLpNorm_ne_top
    refine (ENNReal.toReal_mono hfin h1).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0]
  let T : ℝ → (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    fun ε => if hε : 0 < ε then (commOp hη hε ha hc).extendOfNorm toL2 else 0
  have hTeq : ∀ ε (hε : 0 < ε) (u : Cc1 n m), T ε (toL2 u) = commOp hη hε ha hc u := by
    intro ε hε u
    simp only [T, dif_pos hε]
    exact LinearMap.extendOfNorm_eq hdense ⟨K, hbound ε hε⟩ u
  have hTnorm : ∀ ε, 0 < ε → ‖T ε‖ ≤ K := by
    intro ε hε
    simp only [T, dif_pos hε]
    exact LinearMap.opNorm_extendOfNorm_le hdense hK0 (hbound ε hε)
  refine ⟨T, ?_, ⟨K, hTnorm⟩, ?_⟩
  · intro ε hε u hu hu1 hcu
    have h1 : hu.toLp u = toL2 (⟨u, hu1, hcu⟩ : Cc1 n m) := rfl
    rw [h1, hTeq ε hε, hcomm]
    exact MemLp.coeFn_toLp (commG_memLp hη hε ha hc hu1 hcu)
  · intro u
    rw [Metric.tendsto_nhds]
    intro τ hτ
    obtain ⟨v, hv⟩ := hdense.exists_dist_lt u (show 0 < τ / (2 * (K + 1)) by positivity)
    filter_upwards [commG_tendsto hη (fun i => (ha i).1) hc.1 hc.2 hMa0 hMa v.2.1 v.2.2 (τ / 3)
      (by positivity), self_mem_nhdsWithin] with ε hε1 hε0
    rw [dist_zero_right]
    have hε0' : (0:ℝ) < ε := hε0
    have e1 : T ε u = T ε (u - toL2 v) + commOp hη hε0' ha hc v := by
      rw [← hTeq ε hε0' v, ← map_add, sub_add_cancel]
    have e2 : ‖T ε (u - toL2 v)‖ ≤ K * (τ / (2 * (K + 1))) := by
      refine ((T ε).le_of_opNorm_le (hTnorm ε hε0') _).trans ?_
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hv.le hK0
    have e3 : ‖commOp hη hε0' ha hc v‖ ≤ τ / 3 := by
      change ‖(commG_memLp hη hε0' ha hc v.2.1 v.2.2).toLp _‖ ≤ τ / 3
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hε1
    have e4 : K * (τ / (2 * (K + 1))) ≤ τ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc ‖T ε u‖ = ‖T ε (u - toL2 v) + commOp hη hε0' ha hc v‖ := by rw [e1]
      _ ≤ ‖T ε (u - toL2 v)‖ + ‖commOp hη hε0' ha hc v‖ := norm_add_le _ _
      _ ≤ τ / 2 + τ / 3 := add_le_add (e2.trans e4) e3
      _ < τ := by linarith

end HunterPDE.Friedrichs.FrAux


open MeasureTheory Filter Topology HunterPDE.Friedrichs

theorem solution {n m : ℕ} (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (hη : IsMollifierProfile η)
    (A : Fin n → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (C : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i, (∀ j k, ContDiff ℝ 1 (fun x => A i x j k)) ∧ HasCompactSupport (A i))
    (hC : (∀ j k, Continuous (fun x => C x j k)) ∧ HasCompactSupport C) :
    ∃ T : ℝ → (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      (∀ ε : ℝ, 0 < ε → ∀ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        ∀ hu : MemLp u 2 volume, ContDiff ℝ 1 u → HasCompactSupport u →
          (T ε (hu.toLp u) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
            =ᵐ[volume] commutator η ε A C u) ∧
      (∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ‖T ε‖ ≤ K) ∧
      (∀ u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        Tendsto (fun ε => T ε u) (𝓝[>] 0) (𝓝 0)) :=
  HunterPDE.Friedrichs.FrAux.main η hη A C hA hC
