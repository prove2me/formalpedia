-- Prove2me | solution 1 for Chemotaxis.HigherDim.FlatCore.false_of_flat_core
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:06:39.883017+00:00
-- url     : https://prove2.me/submissions/dbc250d3-1841-4dd4-b450-12e1f89b343e

import Definitions.hex_22.hex_30.Def_Chemotaxis_HigherDim_DomainGeometry
import Definitions.hex_01.hex_fd.Def_Chemotaxis_HigherDim_FlatCoreProfile
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim
/-- First and second derivatives of a C² function along a line. -/
lemma line_derivs {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (v : EuclideanSpace ℝ (Fin n)) :
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => f (x + s • v))
      (fderiv ℝ f (x + s • v) v) s) ∧
    HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hcont : Continuous (fun s : ℝ => x + s • v) := by fun_prop
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    simpa using hcont.tendsto 0
  refine ⟨?_, ?_⟩
  · filter_upwards [ht.eventually hev] with s hs
    exact hs.hasFDerivAt.comp_hasDerivAt s (hpath s)
  · have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hfd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x)
        ((fun s : ℝ => x + s • v) 0) := by simpa using hfd.hasFDerivAt
    have hc := hfd'.comp_hasDerivAt (0 : ℝ) (hpath 0)
    simpa using hc.clm_apply (hasDerivAt_const (0 : ℝ) v)
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
namespace Chemotaxis.HigherDim.FlatCore
/-- Derivative of an integer power of the positive part, including at zero. -/
 lemma posPow_hasDerivAt (j : ℕ) (hj : 2 ≤ j) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (max 0 r) ^ j)
      ((j : ℝ) * (max 0 s) ^ (j - 1)) s := by
  have hj0 : j ≠ 0 := by omega
  have hj1 : j - 1 ≠ 0 := by omega
  rcases lt_trichotomy s 0 with hn | hz | hp
  · have he : (fun r : ℝ => (max 0 r) ^ j) =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds hn] with r hr
      simp [max_eq_left hr.le, hj0]
    have h := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq he
    simpa [max_eq_left hn.le, hj1] using h
  · subst s
    have hleft : HasDerivWithinAt (fun r : ℝ => (max 0 r) ^ j)
        0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      · intro y hy
        have hy' : y ≤ 0 := hy
        simp [max_eq_left hy', hj0]
      · simp [hj0]
    have hright : HasDerivWithinAt (fun r : ℝ => (max 0 r) ^ j)
        0 (Ici 0) 0 := by
      have h : HasDerivAt (fun r : ℝ => r ^ j) 0 0 := by
        simpa [hj1] using (hasDerivAt_pow j (0 : ℝ))
      apply h.hasDerivWithinAt.congr
      · intro y hy
        have hy' : 0 ≤ y := hy
        simp [max_eq_right hy']
      · simp
    have hu : Iic (0 : ℝ) ∪ Ici 0 = univ := by
      ext y
      simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
      exact le_total y 0
    have h := hleft.union hright
    rw [hu, hasDerivWithinAt_univ] at h
    simpa [hj1] using h
  · have he : (fun r : ℝ => (max 0 r) ^ j) =ᶠ[𝓝 s] (fun r => r ^ j) := by
      filter_upwards [lt_mem_nhds hp] with r hr
      rw [max_eq_right hr.le]
    have h := (hasDerivAt_pow j s).congr_of_eventuallyEq he
    simpa [max_eq_right hp.le] using h
/-- First derivative of the positive-part cube. -/
 lemma posCube_deriv (s : ℝ) :
    HasDerivAt (fun r : ℝ => (max 0 r) ^ 3)
      (3 * (max 0 s) ^ 2) s := by
  simpa using posPow_hasDerivAt 3 (by decide) s
/-- Second derivative data for the positive-part cube. -/
 lemma posCube_deriv2 (s : ℝ) :
    HasDerivAt (fun r : ℝ => 3 * (max 0 r) ^ 2)
      (6 * max 0 s) s := by
  have h := (posPow_hasDerivAt 2 (by decide) s).const_mul (3 : ℝ)
  refine h.congr_deriv ?_
  norm_num [← mul_assoc]
/-- The positive-part cube is twice continuously differentiable. -/
 lemma posCube_contDiff : ContDiff ℝ 2 (fun r : ℝ => (max 0 r) ^ 3) := by
  have hsq : ContDiff ℝ 1 (fun r : ℝ => (max 0 r) ^ 2) := by
    refine contDiff_one_iff_deriv.2 ⟨fun s =>
      (posPow_hasDerivAt 2 (by decide) s).differentiableAt, ?_⟩
    have hd : deriv (fun r : ℝ => (max 0 r) ^ 2) =
        fun s => 2 * max 0 s := by
      funext s
      simpa using (posPow_hasDerivAt 2 (by decide) s).deriv
    rw [hd]
    fun_prop
  have hd : deriv (fun r : ℝ => (max 0 r) ^ 3) =
      fun s => 3 * (max 0 s) ^ 2 :=
    funext fun s => (posCube_deriv s).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s => (posCube_deriv s).differentiableAt, by simp, ?_⟩
  rw [hd]
  exact contDiff_const.mul hsq
/-- Coordinate-basis expression for the Laplacian as a sum of diagonal derivatives. -/
 lemma laplacian_diag {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ f x = ∑ i : Fin n, fderiv ℝ (fderiv ℝ f) x
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [iteratedFDeriv_two_apply]
/-- Chain rule for the gradient of a scalar composition. -/
lemma gradient_comp_jet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : ℝ → ℝ} {p' : ℝ}
    (hf : DifferentiableAt ℝ f x) (hp : HasDerivAt p p' (f x)) :
    gradient (fun y => p (f y)) x = p' • gradient f x := by
  have h : fderiv ℝ (fun y => p (f y)) x = p' • fderiv ℝ f x :=
    (hp.comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  apply ext_inner_right ℝ
  intro v
  simp only [inner_gradient_eq_fderiv, real_inner_smul_left, h, _root_.smul_apply,
      smul_eq_mul]
/-- Chain rule for the Laplacian, expressed using local scalar derivative data. -/
lemma laplacian_comp_jet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p p' : ℝ → ℝ} {p'' : ℝ}
    (hf : ContDiffAt ℝ 2 f x)
    (hp : ∀ᶠ s in 𝓝 (f x), HasDerivAt p (p' s) s)
    (hpp : HasDerivAt p' p'' (f x)) :
    Δ (fun y => p (f y)) x =
      p' (f x) * Δ f x + p'' * ‖gradient f x‖ ^ 2 := by
  have hnear : fderiv ℝ (fun y => p (f y)) =ᶠ[𝓝 x]
      (fun y => p' (f y) • fderiv ℝ f y) := by
    filter_upwards [hf.eventually (by simp),
      hf.continuousAt.tendsto.eventually hp] with y hy hy'
    exact (hy'.comp_hasFDerivAt y
      (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hd : HasFDerivAt (fun y => p' (f y)) (p'' • fderiv ℝ f x) x :=
    hpp.comp_hasFDerivAt x (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hd2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hprod := (hd.smul hd2).fderiv
  have hdiag (v : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fderiv ℝ (fun y => p (f y))) x v v =
        p' (f x) * fderiv ℝ (fderiv ℝ f) x v v +
          p'' * (fderiv ℝ f x v) ^ 2 := by
    rw [hnear.fderiv_eq]
    erw [hprod]
    simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have hsum :
      (∑ i : Fin n, (fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i)) ^ 2) =
        ‖gradient f x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_gradient_eq_fderiv, real_inner_comm, EuclideanSpace.basisFun_inner]
  rw [laplacian_diag, laplacian_diag f x]
  simp_rw [hdiag]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
/-- Squared distance from the center, shifted by the core radius squared. -/
 noncomputable def sqShift {n : ℕ} (ρ : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - x₀‖ ^ 2 - ρ ^ 2
/-- The shifted squared distance is smooth to order two. -/
 lemma sqShift_contDiff {n : ℕ} (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (sqShift ρ x₀) := by
  have h : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => x - x₀) :=
    contDiff_id.sub contDiff_const
  exact (h.norm_sq ℝ).sub contDiff_const
/-- Fréchet derivative of the shifted squared distance. -/
 lemma sqShift_fderiv {n : ℕ} (ρ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (sqShift ρ x₀) x = (2 : ℝ) • innerSL ℝ (x - x₀) := by
  have h := (((hasFDerivAt_id x).sub_const x₀).norm_sq.sub_const (ρ ^ 2)).fderiv
  rw [ContinuousLinearMap.comp_id] at h
  rw [two_smul, ← two_nsmul]
  exact h
/-- Gradient of the shifted squared distance. -/
 lemma sqShift_gradient {n : ℕ} (ρ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    gradient (sqShift ρ x₀) x = (2 : ℝ) • (x - x₀) := by
  apply ext_inner_right ℝ
  intro v
  simp only [inner_gradient_eq_fderiv, sqShift_fderiv, _root_.smul_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_smul_left]
/-- Second directional derivative of the shifted squared distance. -/
 lemma sqShift_diag {n : ℕ} (ρ : ℝ) (x₀ x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (sqShift ρ x₀)) x v v = 2 * ‖v‖ ^ 2 := by
  have hline := (line_derivs (x := x) (sqShift_contDiff ρ x₀).contDiffAt v).2
  have he : (fun s : ℝ => fderiv ℝ (sqShift ρ x₀) (x + s • v) v) =
      fun s => 2 * inner ℝ (x - x₀) v + s * (2 * ‖v‖ ^ 2) := by
    funext s
    have hv : x + s • v - x₀ = (x - x₀) + s • v := by abel
    rw [sqShift_fderiv, hv]
    simp only [_root_.smul_apply, smul_eq_mul, innerSL_apply_apply, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [he] at hline
  have hlin : HasDerivAt
      (fun s : ℝ => 2 * inner ℝ (x - x₀) v + s * (2 * ‖v‖ ^ 2))
      (2 * ‖v‖ ^ 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (2 * ‖v‖ ^ 2)).const_add
      (2 * inner ℝ (x - x₀) v))
  exact hline.unique hlin
/-- Laplacian of the shifted squared distance, also in dimension zero. -/
 lemma sqShift_laplacian {n : ℕ} (ρ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    Δ (sqShift ρ x₀) x = 2 * (n : ℝ) := by
  rw [laplacian_diag]
  simp_rw [sqShift_diag, (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one]
  simp
  ring
/-- The flat-core profile is nonnegative. -/
lemma coreProfile_nonneg {n : ℕ} (ρ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ coreProfile ρ x₀ x := by
  unfold coreProfile
  positivity
/-- The flat-core profile is C² across the core interface. -/
lemma coreProfile_contDiff {n : ℕ} (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (coreProfile ρ x₀) :=
  posCube_contDiff.comp (sqShift_contDiff ρ x₀)
/-- The flat-core gradient is a nonnegative radial multiple. -/
lemma coreProfile_gradient {n : ℕ} (ρ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    gradient (coreProfile ρ x₀) x =
      (6 * (max 0 (‖x - x₀‖ ^ 2 - ρ ^ 2)) ^ 2) • (x - x₀) := by
  change gradient (fun y => (max 0 (sqShift ρ x₀ y)) ^ 3) x = _
  rw [gradient_comp_jet ((sqShift_contDiff ρ x₀).differentiable (by norm_num) x)
    (posCube_deriv (sqShift ρ x₀ x)), sqShift_gradient, smul_smul]
  congr 1
  simp only [sqShift]
  ring
/-- The flat-core Laplacian formula, valid on both sides and at the interface. -/
lemma coreProfile_laplacian {n : ℕ} (ρ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    Δ (coreProfile ρ x₀) x =
      6 * (n : ℝ) * (max 0 (‖x - x₀‖ ^ 2 - ρ ^ 2)) ^ 2 +
      24 * ‖x - x₀‖ ^ 2 * max 0 (‖x - x₀‖ ^ 2 - ρ ^ 2) := by
  change Δ (fun y => (max 0 (sqShift ρ x₀ y)) ^ 3) x = _
  rw [laplacian_comp_jet (p' := fun s => 3 * (max 0 s) ^ 2)
    (sqShift_contDiff ρ x₀).contDiffAt (Eventually.of_forall posCube_deriv)
    (posCube_deriv2 (sqShift ρ x₀ x)),
    sqShift_gradient, sqShift_laplacian, norm_smul, Real.norm_eq_abs]
  norm_num [sqShift]
  ring
/-- Bound the profile and its Laplacian throughout the closed comparison ball. -/
lemma coreProfile_bounds {n : ℕ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (x₀ x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x - x₀‖ ≤ R) :
    coreProfile ρ x₀ x ≤ (R ^ 2 - ρ ^ 2) ^ 3 ∧
    Δ (coreProfile ρ x₀) x ≤
      6 * (n : ℝ) * (R ^ 2 - ρ ^ 2) ^ 2 + 24 * R ^ 2 * (R ^ 2 - ρ ^ 2) := by
  have hR : 0 < R := hρ.trans hρR
  have hr2 : ‖x - x₀‖ ^ 2 ≤ R ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx)
      (add_nonneg hR.le (norm_nonneg (x - x₀)))]
  have hs0 : 0 ≤ R ^ 2 - ρ ^ 2 := by
    have : ρ ^ 2 ≤ R ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hρR.le) (add_nonneg hR.le hρ.le)]
    linarith
  have hs : max 0 (‖x - x₀‖ ^ 2 - ρ ^ 2) ≤ R ^ 2 - ρ ^ 2 :=
    max_le hs0 (by linarith)
  have hpos : 0 ≤ max 0 (‖x - x₀‖ ^ 2 - ρ ^ 2) := le_max_left _ _
  constructor
  · unfold coreProfile
    gcongr
  · rw [coreProfile_laplacian]
    gcongr
end Chemotaxis.HigherDim.FlatCore
end

section
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
namespace Chemotaxis.HigherDim.FlatCore
/-- Time-dependent barrier for the transformed unknown. -/
 noncomputable def barrier {n : ℕ} (ρ θ σ τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  θ * coreProfile ρ x₀ x + σ * (τ - t)
/-- Joint continuity of the barrier. -/
 lemma barrier_continuous {n : ℕ} (ρ θ σ τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) => barrier ρ θ σ τ x₀ q.1 q.2) := by
  have hP : Continuous (coreProfile ρ x₀) := (coreProfile_contDiff ρ x₀).continuous
  unfold barrier
  exact (continuous_const.mul (hP.comp continuous_snd)).add
    (continuous_const.mul (continuous_const.sub continuous_fst))
/-- Spatial C² regularity of the barrier. -/
 lemma barrier_contDiff {n : ℕ} (ρ θ σ τ t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (barrier ρ θ σ τ x₀ t) :=
  (contDiff_const.mul (coreProfile_contDiff ρ x₀)).add contDiff_const
/-- Spatial gradient of the barrier. -/
 lemma barrier_gradient {n : ℕ} (ρ θ σ τ t : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    gradient (barrier ρ θ σ τ x₀ t) x =
      θ • gradient (coreProfile ρ x₀) x := by
  have h : HasDerivAt (fun r : ℝ => θ * r + σ * (τ - t))
      θ (coreProfile ρ x₀ x) := by
    simpa using (((hasDerivAt_id (coreProfile ρ x₀ x)).const_mul θ).add_const
      (σ * (τ - t)))
  exact gradient_comp_jet ((coreProfile_contDiff ρ x₀).differentiable (by norm_num) x) h
/-- Spatial Laplacian of the barrier. -/
 lemma barrier_laplacian {n : ℕ} (ρ θ σ τ t : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    Δ (barrier ρ θ σ τ x₀ t) x = θ * Δ (coreProfile ρ x₀) x := by
  have h (r : ℝ) : HasDerivAt (fun s : ℝ => θ * s + σ * (τ - t)) θ r := by
    simpa using (((hasDerivAt_id r).const_mul θ).add_const (σ * (τ - t)))
  have hh := laplacian_comp_jet (p' := fun _ => θ)
    ((coreProfile_contDiff ρ x₀).contDiffAt (x := x)) (Eventually.of_forall h)
    (hasDerivAt_const (coreProfile ρ x₀ x) θ)
  simp only [zero_mul, add_zero] at hh
  exact hh
/-- Time derivative of the barrier. -/
 lemma barrier_hasDerivAt {n : ℕ} (ρ θ σ τ t : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => barrier ρ θ σ τ x₀ s x) (-σ) t := by
  have h := (((hasDerivAt_id t).const_sub τ).const_mul σ).const_add
    (θ * coreProfile ρ x₀ x)
  simpa [barrier] using h
/-- The radial gradient sign on the annulus extends to the entire ball
because the gradient vanishes in the flat core. -/
 lemma barrier_grad_sign {n : ℕ} {ρ R χ p c θ σ τ t : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hχ : 0 < χ) (hp : 0 < p) (hθ : 0 < θ)
    (hθ₁ : θ * (6 * R * (R ^ 2 - ρ ^ 2) ^ 2) ≤ χ * p * c / 2)
    (x₀ x G : EuclideanSpace ℝ (Fin n)) (hx : ‖x - x₀‖ ≤ R)
    (hG : ρ ≤ ‖x - x₀‖ → c * ‖x - x₀‖ ≤ inner ℝ G (x - x₀)) :
    ‖gradient (barrier ρ θ σ τ x₀ t) x‖ ^ 2 ≤
      χ * p * inner ℝ G (gradient (barrier ρ θ σ τ x₀ t) x) := by
  let r := ‖x - x₀‖
  let s := max 0 (r ^ 2 - ρ ^ 2)
  let A := θ * (6 * s ^ 2)
  have hr : 0 ≤ r := norm_nonneg _
  have hrR : r ≤ R := hx
  have hR : 0 < R := hρ.trans hρR
  have hs : 0 ≤ s := le_max_left _ _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hgrad : gradient (barrier ρ θ σ τ x₀ t) x = A • (x - x₀) := by
    rw [barrier_gradient, coreProfile_gradient, smul_smul]
  rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_nonneg hA, real_inner_smul_right]
  change (A * r) ^ 2 ≤ χ * p * (A * inner ℝ G (x - x₀))
  by_cases hz : s = 0
  · simp [A, hz]
  have hrho : ρ ≤ r := by
    by_contra h
    have hlt : r < ρ := lt_of_not_ge h
    have hsq : r ^ 2 ≤ ρ ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlt.le) (add_nonneg hρ.le hr)]
    exact hz (max_eq_left (by linarith))
  have hRad : 0 ≤ R ^ 2 - ρ ^ 2 := by
    have : ρ ^ 2 ≤ R ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hρR.le) (add_nonneg hR.le hρ.le)]
    linarith
  have hsle : s ≤ R ^ 2 - ρ ^ 2 := by
    have hsq : r ^ 2 ≤ R ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hrR) (add_nonneg hR.le hr)]
    exact max_le hRad (by linarith)
  have hAr : A * r ≤ χ * p * c / 2 := by
    calc
      A * r = θ * (6 * r * s ^ 2) := by dsimp [A]; ring
      _ ≤ θ * (6 * R * (R ^ 2 - ρ ^ 2) ^ 2) := by gcongr
      _ ≤ χ * p * c / 2 := hθ₁
  have hAr' : A * r ≤ χ * p * c := by
    linarith [mul_nonneg hA hr]
  have hArG : A * r * r ≤ χ * p * inner ℝ G (x - x₀) := by
    calc
      A * r * r ≤ (χ * p * c) * r := mul_le_mul_of_nonneg_right hAr' hr
      _ = (χ * p) * (c * r) := by ring
      _ ≤ χ * p * inner ℝ G (x - x₀) :=
        mul_le_mul_of_nonneg_left (hG hrho) (by positivity)
  calc
    (A * r) ^ 2 = A * (A * r * r) := by ring
    _ ≤ A * (χ * p * inner ℝ G (x - x₀)) := mul_le_mul_of_nonneg_left hArG hA
    _ = χ * p * (A * inner ℝ G (x - x₀)) := by ring
/-- Cancel a positive reciprocal exponent on a nonnegative base. -/
 lemma rpow_recip_cancel {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    (q ^ (1 / p)) ^ p = q := by
  rw [← Real.rpow_mul hq, show (1 / p) * p = 1 by field_simp [hp.ne'], Real.rpow_one]
/-- Multiplying a positive-base power by its base increments the exponent. -/
 lemma rpow_sub_one_mul {q : ℝ} (hq : 0 < q) (p : ℝ) :
    q ^ (p - 1) * q = q ^ p := by
  calc
    q ^ (p - 1) * q = q ^ (p - 1) * q ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = q ^ (p - 1 + 1) := (Real.rpow_add hq _ _).symm
    _ = q ^ p := by rw [sub_add_cancel]
/-- At a point where the transformed gradient has the favorable sign,
the transformed equation implies the indicated scalar differential inequality.
No differentiation of the coefficient fields is involved. -/
 lemma transformed_ineq {n : ℕ} {p m χ a b α t D : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {x G : EuclideanSpace ℝ (Fin n)}
    (hp : 0 < p) (hm : 0 < m) (hpm : p + m = 1)
    (hb : 0 ≤ b)
    (hu : 0 < u t x) (hs : ContDiffAt ℝ 2 (u t) x)
    (ht : DifferentiableAt ℝ (fun s => u s x) t)
    (heq : deriv (fun s => u s x) t = Δ (u t) x -
      χ * (m * u t x ^ (m - 1) * inner ℝ G (gradient (u t) x) + D * u t x ^ m) +
      u t x * (a - b * u t x ^ α))
    (hg : ‖gradient (fun y => u t y ^ p) x‖ ^ 2 ≤
      χ * p * inner ℝ G (gradient (fun y => u t y ^ p) x)) :
    deriv (fun s => u s x ^ p) t ≤
      Δ (fun y => u t y ^ p) x - χ * p * D + a * p * u t x ^ p := by
  let U := u t x
  let Q := p * U ^ (p - 1)
  let S := U ^ m
  let A := ‖gradient (u t) x‖ ^ 2
  let B := inner ℝ G (gradient (u t) x)
  have hU : 0 < U := hu
  have hQ : 0 < Q := mul_pos hp (Real.rpow_pos_of_pos hU _)
  have hS : 0 < S := Real.rpow_pos_of_pos hU _
  have hQS : Q * S = p := by
    change p * U ^ (p - 1) * U ^ m = p
    rw [mul_assoc, ← Real.rpow_add hU, show p - 1 + m = 0 by linarith,
      Real.rpow_zero, mul_one]
  have hQU : Q * U = p * U ^ p := by
    change p * U ^ (p - 1) * U = _
    rw [mul_assoc, rpow_sub_one_mul hU]
  have hSm : U ^ (m - 1) = S / U :=
    (eq_div_iff hU.ne').2 (rpow_sub_one_mul hU m)
  have hshift : U ^ (p - 2) * U = U ^ (p - 1) := by
    simpa only [show p - 1 - 1 = p - 2 by ring] using
      rpow_sub_one_mul hU (p - 1)
  have hcoef : p * (p - 1) * U ^ (p - 2) = -(Q * m / U) := by
    rw [← neg_div]
    apply (eq_div_iff hU.ne').2
    calc
      p * (p - 1) * U ^ (p - 2) * U =
          p * (p - 1) * (U ^ (p - 2) * U) := by ring
      _ = -(Q * m) := by
        rw [hshift]
        change p * (p - 1) * U ^ (p - 1) = -(p * U ^ (p - 1) * m)
        rw [show p - 1 = -m by linarith]
        ring
  have hgrad : gradient (fun y => u t y ^ p) x = Q • gradient (u t) x :=
    gradient_comp_jet (hs.differentiableAt (by norm_num))
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl hU.ne'))
  have hfirst : ∀ᶠ s in 𝓝 U, HasDerivAt (fun r : ℝ => r ^ p)
      (p * s ^ (p - 1)) s := by
    filter_upwards [lt_mem_nhds hU] with s h
    exact Real.hasDerivAt_rpow_const (Or.inl h.ne')
  have hsecond : HasDerivAt (fun s : ℝ => p * s ^ (p - 1))
      (p * (p - 1) * U ^ (p - 2)) U := by
    have h := (Real.hasDerivAt_rpow_const (x := U) (p := p - 1)
      (Or.inl hU.ne')).const_mul p
    simpa only [show p - 1 - 1 = p - 2 by ring, mul_assoc] using h
  have hlap : Δ (fun y => u t y ^ p) x =
      Q * Δ (u t) x - (Q * m / U) * A := by
    have hh := laplacian_comp_jet hs hfirst hsecond
    change Δ (fun y => u t y ^ p) x =
      Q * Δ (u t) x + (p * (p - 1) * U ^ (p - 2)) * A at hh
    rw [hcoef] at hh
    linarith only [hh]
  have htime : deriv (fun s => u s x ^ p) t = Q * deriv (fun s => u s x) t := by
    have hh := (ht.hasDerivAt.rpow_const (p := p) (Or.inl hU.ne')).deriv
    change deriv (fun s => u s x ^ p) t =
      deriv (fun s => u s x) t * p * U ^ (p - 1) at hh
    rw [hh]
    dsimp [Q]
    ring
  rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos hQ, real_inner_smul_right] at hg
  have h1 : Q * (Q * A) ≤ Q * (χ * p * B) := by
    dsimp [A, B]
    nlinarith only [hg]
  have h2 : Q * A ≤ χ * p * B := le_of_mul_le_mul_left h1 hQ
  have h3 : p * A ≤ p * (χ * S * B) := by
    calc
      p * A = (Q * A) * S := by rw [← hQS]; ring
      _ ≤ (χ * p * B) * S := mul_le_mul_of_nonneg_right h2 hS.le
      _ = p * (χ * S * B) := by ring
  have h4 : A ≤ χ * S * B := le_of_mul_le_mul_left h3 hp
  have hchem : (Q * m / U) * (A - χ * S * B) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h4)
  have hlog : 0 ≤ b * Q * U * U ^ α :=
    mul_nonneg (mul_nonneg (mul_nonneg hb hQ.le) hU.le) (Real.rpow_nonneg hU.le α)
  change deriv (fun s => u s x) t =
    Δ (u t) x - χ * (m * U ^ (m - 1) * B + D * S) +
      U * (a - b * U ^ α) at heq
  change deriv (fun s => u s x ^ p) t ≤
    Δ (fun y => u t y ^ p) x - χ * p * D + a * p * U ^ p
  calc
    deriv (fun s => u s x ^ p) t =
        Q * (Δ (u t) x - χ * (m * U ^ (m - 1) * B + D * S) +
          U * (a - b * U ^ α)) := by rw [htime, heq]
    _ = (Q * Δ (u t) x - (Q * m / U) * A) - χ * (Q * S) * D +
          a * (Q * U) + (Q * m / U) * (A - χ * S * B) - b * Q * U * U ^ α := by
      rw [hSm]
      ring
    _ = Δ (fun y => u t y ^ p) x - χ * p * D + a * p * U ^ p +
          (Q * m / U) * (A - χ * S * B) - b * Q * U * U ^ α := by
      rw [← hlap, hQS, hQU]
      ring
    _ ≤ _ := by linarith only [hchem, hlog]
/-- A continuous function on a compact cylinder, initially positive and
negative at a terminal point, has an earliest zero strictly before the
terminal time. It is nonnegative on the preceding closed cylinder. -/
 lemma first_contact {n : ℕ} {τ : ℝ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hτ : 0 < τ)
    (hK : IsCompact K) (hf : ContinuousOn f (Icc 0 τ ×ˢ K))
    (hinit : ∀ y ∈ K, 0 < f (0, y))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ K) (hend : f (τ, x₀) < 0) :
    ∃ t ∈ Ioo 0 τ, ∃ x ∈ K, f (t, x) = 0 ∧
      ∀ s ∈ Icc 0 t, ∀ y ∈ K, 0 ≤ f (s, y) := by
  have hcross (T : ℝ) (hT : T ∈ Icc 0 τ) (y : EuclideanSpace ℝ (Fin n))
      (hy : y ∈ K) (hneg : f (T, y) < 0) :
      ∃ s ∈ Icc 0 T, f (s, y) = 0 ∧ s < T := by
    have hpath : Continuous (fun s : ℝ => (s, y)) :=
      continuous_id.prodMk continuous_const
    have hcont : ContinuousOn (fun s : ℝ => f (s, y)) (Icc 0 T) :=
      hf.comp' hpath.continuousOn
        (fun s hs => ⟨⟨hs.1, hs.2.trans hT.2⟩, hy⟩)
    have hz : (0 : ℝ) ∈ Icc (f (T, y)) (f (0, y)) :=
      ⟨hneg.le, (hinit y hy).le⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hT.1 hcont hz
    refine ⟨s, hs, hs0, lt_of_le_of_ne hs.2 ?_⟩
    intro he
    subst s
    linarith
  obtain ⟨s₀, hs₀, hz₀, hsτ⟩ := hcross τ ⟨hτ.le, le_rfl⟩ x₀ hx₀ hend
  let C := (Icc 0 τ ×ˢ K) ∩ f ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed C :=
    hf.preimage_isClosed_of_isClosed (isClosed_Icc.prod hK.isClosed) isClosed_singleton
  have hcompact : IsCompact C :=
    (isCompact_Icc.prod hK).of_isClosed_subset hclosed inter_subset_left
  have hC : (s₀, x₀) ∈ C := ⟨⟨hs₀, hx₀⟩, hz₀⟩
  obtain ⟨⟨t, x⟩, htx, hmin⟩ :=
    hcompact.exists_isMinOn ⟨(s₀, x₀), hC⟩ continuous_fst.continuousOn
  have ht : t ∈ Icc 0 τ := htx.1.1
  have hx : x ∈ K := htx.1.2
  have hzero : f (t, x) = 0 := htx.2
  have ht0 : 0 < t := by
    by_contra h
    have ht' : t = 0 := by linarith [ht.1]
    subst t
    linarith [hinit x hx]
  have htτ : t < τ := lt_of_le_of_lt ((isMinOn_iff.1 hmin) _ hC) hsτ
  refine ⟨t, ⟨ht0, htτ⟩, x, hx, hzero, ?_⟩
  intro s hs y hy
  by_contra h
  have hneg : f (s, y) < 0 := lt_of_not_ge h
  obtain ⟨r, hr, hr0, hrs⟩ := hcross s ⟨hs.1, hs.2.trans ht.2⟩ y hy hneg
  have hrC : (r, y) ∈ C := ⟨⟨⟨hr.1, hr.2.trans (hs.2.trans ht.2)⟩, hy⟩, hr0⟩
  have hle : t ≤ r := (isMinOn_iff.1 hmin) _ hrC
  linarith [hs.2]
end Chemotaxis.HigherDim.FlatCore
end

open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.FlatCore

theorem solution {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {ρ R χ m a b α d c θ σ τ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hχ : 0 < χ) (hm : 0 < m) (hm1 : m < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < d) (hθ : 0 < θ) (hτ : 0 < τ)
    (hσ : σ = χ * (1 - m) * d / 4)
    (hθ₁ : θ * (6 * R * (R ^ 2 - ρ ^ 2) ^ 2) ≤ χ * (1 - m) * c / 2)
    (hθ₂ : θ * (6 * (n : ℝ) * (R ^ 2 - ρ ^ 2) ^ 2 + 24 * R ^ 2 * (R ^ 2 - ρ ^ 2)
      + a * (1 - m) * (R ^ 2 - ρ ^ 2) ^ 3) ≤ σ)
    (haτ : a * (1 - m) * τ ≤ 1)
    {u D : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2)
      (Icc 0 τ ×ˢ Metric.closedBall x₀ R))
    (hpos : ∀ t ∈ Icc 0 τ, ∀ x ∈ Metric.closedBall x₀ R, 0 < u t x)
    (hspace : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Metric.ball x₀ R, ContDiffAt ℝ 2 (u t) x)
    (htime : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Metric.ball x₀ R, DifferentiableAt ℝ (fun s => u s x) t)
    (heq : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Metric.ball x₀ R,
      deriv (fun s => u s x) t = Δ (u t) x
        - χ * (m * u t x ^ (m - 1) * inner ℝ (G t x) (gradient (u t) x) + D t x * u t x ^ m)
        + u t x * (a - b * u t x ^ α))
    (hD : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Metric.ball x₀ R, d ≤ D t x)
    (hG : ∀ t ∈ Ioo 0 τ, ∀ x ∈ Metric.ball x₀ R, ρ ≤ ‖x - x₀‖ →
      c * ‖x - x₀‖ ≤ inner ℝ (G t x) (x - x₀))
    (hinit : ∀ x ∈ Metric.closedBall x₀ R,
      u 0 x < (θ * coreProfile ρ x₀ x + σ * τ) ^ (1 / (1 - m)))
    (hside : ∀ t ∈ Icc 0 τ, ∀ x ∈ Metric.sphere x₀ R,
      u t x < (θ * (R ^ 2 - ρ ^ 2) ^ 3) ^ (1 / (1 - m))) :
    False := by
  let E := EuclideanSpace ℝ (Fin n)
  let p : ℝ := 1 - m
  let K : Set E := Metric.closedBall x₀ R
  let z (t : ℝ) (x : E) : ℝ := u t x ^ p
  let Z (t : ℝ) (x : E) : ℝ := barrier ρ θ σ τ x₀ t x
  let f (q : ℝ × E) : ℝ := Z q.1 q.2 - z q.1 q.2
  have hp : 0 < p := sub_pos.mpr hm1
  have hpm : p + m = 1 := by dsimp [p]; ring
  have hR : 0 < R := hρ.trans hρR
  have hσp : σ = χ * p * d / 4 := hσ
  have hσpos : 0 < σ := by rw [hσp]; positivity
  have hRad : 0 < R ^ 2 - ρ ^ 2 := by
    rw [show R ^ 2 - ρ ^ 2 = (R - ρ) * (R + ρ) by ring]
    exact mul_pos (sub_pos.mpr hρR) (add_pos hR hρ)
  have hθa : 0 < θ * (R ^ 2 - ρ ^ 2) ^ 3 := by positivity
  have hx₀ : x₀ ∈ K := Metric.mem_closedBall_self hR.le
  have hzcont : ContinuousOn (fun q : ℝ × E => z q.1 q.2) (Icc 0 τ ×ˢ K) :=
    ((Real.continuous_rpow_const hp.le).continuousOn (s := univ)).comp' hcont
      (fun _ _ => mem_univ _)
  have hfcont : ContinuousOn f (Icc 0 τ ×ˢ K) :=
    (barrier_continuous ρ θ σ τ x₀).continuousOn.sub hzcont
  -- Raise the initial and lateral inequalities to the positive power p.
  have hinit' : ∀ x ∈ K, 0 < f (0, x) := by
    intro x hx
    have hP := coreProfile_nonneg ρ x₀ x
    have hZ0 : 0 < Z 0 x := by
      change 0 < θ * coreProfile ρ x₀ x + σ * (τ - 0)
      rw [sub_zero]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hθ.le hP) (mul_pos hσpos hτ)
    have hu0 : 0 < u 0 x := hpos 0 ⟨le_rfl, hτ.le⟩ x hx
    have hh : u 0 x < (Z 0 x) ^ (1 / p) := by
      simpa only [Z, barrier, p, sub_zero] using hinit x hx
    have hlt := Real.rpow_lt_rpow hu0.le hh hp
    rw [rpow_recip_cancel hp hZ0.le] at hlt
    change 0 < Z 0 x - z 0 x
    exact sub_pos.mpr hlt
  have hside' : ∀ t ∈ Icc 0 τ, ∀ x ∈ Metric.sphere x₀ R, z t x < Z t x := by
    intro t ht x hx
    have hdist : dist x x₀ = R := Metric.mem_sphere.mp hx
    have hxc : x ∈ K := Metric.mem_closedBall.mpr hdist.le
    have hr : ‖x - x₀‖ = R := by simpa only [dist_eq_norm] using hdist
    have hP : coreProfile ρ x₀ x = (R ^ 2 - ρ ^ 2) ^ 3 := by
      simp only [coreProfile, hr, max_eq_right hRad.le]
    have hh := Real.rpow_lt_rpow (hpos t ht x hxc).le (hside t ht x hx) hp
    rw [rpow_recip_cancel hp hθa.le] at hh
    have hle : θ * (R ^ 2 - ρ ^ 2) ^ 3 ≤ Z t x := by
      change _ ≤ θ * coreProfile ρ x₀ x + σ * (τ - t)
      rw [hP]
      have hnonneg := mul_nonneg hσpos.le (sub_nonneg.mpr ht.2)
      linarith only [hnonneg]
    exact lt_of_lt_of_le hh hle
  -- At the terminal center the barrier is zero, whereas z is positive.
  have hZτ : Z τ x₀ = 0 := by
    simp [Z, barrier, coreProfile, max_eq_left (neg_nonpos.mpr (sq_nonneg ρ))]
  have hend : f (τ, x₀) < 0 := by
    have hzpos : 0 < z τ x₀ :=
      Real.rpow_pos_of_pos (hpos τ ⟨hτ.le, le_rfl⟩ x₀ hx₀) p
    change Z τ x₀ - z τ x₀ < 0
    rw [hZτ]
    linarith only [hzpos]
  -- Take the earliest zero of the difference on the compact cylinder.
  obtain ⟨t, ht, x, hx, hzero, hmin⟩ :=
    first_contact hτ (isCompact_closedBall x₀ R) hfcont hinit' hx₀ hend
  have hti : t ∈ Icc 0 τ := ⟨ht.1.le, ht.2.le⟩
  have hzx : z t x = Z t x := by
    change Z t x - z t x = 0 at hzero
    linarith only [hzero]
  have hxt : x ∈ Metric.ball x₀ R := by
    have hle : dist x x₀ ≤ R := Metric.mem_closedBall.mp hx
    rcases lt_or_eq_of_le hle with hlt | he
    · exact Metric.mem_ball.mpr hlt
    · exact ((ne_of_lt (hside' t hti x (Metric.mem_sphere.mpr he))) hzx).elim
  have hnorm : ‖x - x₀‖ ≤ R := by
    simpa only [dist_eq_norm] using (Metric.mem_closedBall.mp hx)
  have hu : 0 < u t x := hpos t hti x hx
  have huc := hspace t ht x hxt
  have hzC : ContDiffAt ℝ 2 (z t) x :=
    huc.rpow_const_of_ne (p := p) hu.ne'
  have hZC : ContDiffAt ℝ 2 (Z t) x :=
    (barrier_contDiff ρ θ σ τ t x₀).contDiffAt
  -- Spatial local minimum of Z-z at the contact.
  have hminspace : IsLocalMin (fun y => Z t y - z t y) x := by
    change ∀ᶠ y in 𝓝 x, Z t x - z t x ≤ Z t y - z t y
    filter_upwards [Metric.isOpen_ball.mem_nhds hxt] with y hy
    have hyK : y ∈ K := Metric.ball_subset_closedBall hy
    have hny := hmin t ⟨ht.1.le, le_rfl⟩ y hyK
    change 0 ≤ Z t y - z t y at hny
    rw [hzx, sub_self]
    exact hny
  have hgrad_eq : gradient (z t) x = gradient (Z t) x := by
    have hd := ((hZC.differentiableAt (by norm_num)).hasFDerivAt.sub
      (hzC.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => Z t y - z t y) x =
      fderiv ℝ (Z t) x - fderiv ℝ (z t) x at hd
    have h0 := hminspace.fderiv_eq_zero
    rw [hd] at h0
    have he := sub_eq_zero.mp h0
    simp only [gradient, he]
  have hlap : Δ (z t) x ≤ Δ (Z t) x := by
    have h0 := laplacian_nonneg_of_isLocalMin (hZC.sub hzC) hminspace
    have he := hZC.laplacian_sub hzC
    change Δ (fun y => Z t y - z t y) x = Δ (Z t) x - Δ (z t) x at he
    rw [he] at h0
    exact sub_nonneg.mp h0
  -- Left-sided time minimum, so z_t >= -σ.
  have hzT : HasDerivAt (fun s => z s x) (deriv (fun s => z s x) t) t :=
    (((htime t ht x hxt).hasDerivAt.rpow_const (p := p)
      (Or.inl hu.ne')).differentiableAt).hasDerivAt
  have hZT : HasDerivAt (fun s => Z s x) (-σ) t :=
    barrier_hasDerivAt ρ θ σ τ t x₀ x
  have hdt : -σ - deriv (fun s => z s x) t ≤ 0 := by
    apply deriv_nonpos_of_left_min ht.1 (hZT.sub hzT)
    intro s hs
    have hh := hmin s hs x hx
    change 0 ≤ Z s x - z s x at hh
    change Z t x - z t x ≤ Z s x - z s x
    rw [hzx, sub_self]
    exact hh
  -- The gradient sign at the contact and the transformed differential inequality.
  have hsign : ‖gradient (z t) x‖ ^ 2 ≤
      χ * p * inner ℝ (G t x) (gradient (z t) x) := by
    rw [hgrad_eq]
    exact barrier_grad_sign (σ := σ) (τ := τ) (t := t)
      hρ hρR hχ hp hθ hθ₁ x₀ x (G t x) hnorm (hG t ht x hxt)
  have hineq : deriv (fun s => z s x) t ≤
      Δ (z t) x - χ * p * D t x + a * p * z t x :=
    transformed_ineq hp hm hpm hb hu huc (htime t ht x hxt)
      (heq t ht x hxt) hsign
  have hPbd := coreProfile_bounds hρ hρR x₀ x hnorm
  have haP : 0 ≤ a * p := mul_nonneg ha hp.le
  have hsp : θ * Δ (coreProfile ρ x₀) x +
      a * p * (θ * coreProfile ρ x₀ x) ≤ σ := by
    calc
      _ ≤ θ * (6 * (n : ℝ) * (R ^ 2 - ρ ^ 2) ^ 2 +
            24 * R ^ 2 * (R ^ 2 - ρ ^ 2)) +
          a * p * (θ * (R ^ 2 - ρ ^ 2) ^ 3) :=
        add_le_add (mul_le_mul_of_nonneg_left hPbd.2 hθ.le)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hPbd.1 hθ.le) haP)
      _ = θ * (6 * (n : ℝ) * (R ^ 2 - ρ ^ 2) ^ 2 +
            24 * R ^ 2 * (R ^ 2 - ρ ^ 2) +
            a * p * (R ^ 2 - ρ ^ 2) ^ 3) := by ring
      _ ≤ σ := hθ₂
  have htimebd : a * p * (σ * (τ - t)) ≤ σ := by
    calc
      _ = σ * ((a * p) * (τ - t)) := by ring
      _ ≤ σ * ((a * p) * τ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith only [ht.1]) haP) hσpos.le
      _ ≤ σ * 1 := mul_le_mul_of_nonneg_left haτ hσpos.le
      _ = σ := mul_one _
  have hdiv : 4 * σ ≤ χ * p * D t x := by
    have hh := mul_le_mul_of_nonneg_left (hD t ht x hxt) (mul_nonneg hχ.le hp.le)
    linarith only [hh, hσp]
  have hlap' : Δ (z t) x ≤ θ * Δ (coreProfile ρ x₀) x := by
    calc
      _ ≤ Δ (Z t) x := hlap
      _ = _ := barrier_laplacian ρ θ σ τ t x₀ x
  have hupper : deriv (fun s => z s x) t ≤ -2 * σ := by
    calc
      _ ≤ Δ (z t) x - χ * p * D t x + a * p * z t x := hineq
      _ ≤ θ * Δ (coreProfile ρ x₀) x - 4 * σ + a * p * Z t x := by
        rw [hzx]
        linarith only [hlap', hdiv]
      _ = (θ * Δ (coreProfile ρ x₀) x + a * p * (θ * coreProfile ρ x₀ x)) -
            4 * σ + a * p * (σ * (τ - t)) := by
        dsimp [Z, barrier]
        ring
      _ ≤ -2 * σ := by linarith only [hsp, htimebd]
  linarith only [hdt, hupper, hσpos]
