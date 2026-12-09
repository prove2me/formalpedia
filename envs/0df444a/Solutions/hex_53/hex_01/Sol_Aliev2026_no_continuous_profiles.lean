-- Prove2me | solution 1 for Aliev2026.no_continuous_profiles
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T18:00:30.144879+00:00
-- url     : https://prove2.me/submissions/f7a336ad-9323-4a9e-aeb5-a708b328a55c

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed

open MeasureTheory
open scoped Convolution

namespace Aliev2026SmoothAux

noncomputable def bump : ContDiffBump (0 : ℝ) :=
  { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

noncomputable def φ : ℝ → ℝ := bump.normed volume

theorem φ_contDiff : ContDiff ℝ 2 φ := bump.contDiff_normed

theorem φ_hasCompactSupport : HasCompactSupport φ := bump.hasCompactSupport_normed

theorem φ_integral : ∫ y : ℝ, φ y ∂volume = 1 := bump.integral_normed

theorem φ_continuous : Continuous φ := φ_contDiff.continuous

/-- Mollification of a continuous profile by `φ`. -/
noncomputable def smooth (g : ℝ → ℝ) : ℝ → ℝ :=
  φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g

theorem smooth_contDiff {g : ℝ → ℝ} (hg : Continuous g) : ContDiff ℝ 2 (smooth g) :=
  φ_hasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) φ_contDiff
    hg.locallyIntegrable

theorem smooth_apply (g : ℝ → ℝ) (z : ℝ) :
    smooth g z = ∫ y : ℝ, φ y * g (z - y) ∂volume := by
  rw [smooth, MeasureTheory.convolution_mul]

theorem integrable_φ_mul {g : ℝ → ℝ} (hg : Continuous g) (z : ℝ) :
    Integrable (fun y : ℝ => φ y * g (z - y)) volume := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact φ_continuous.mul (hg.comp (continuous_const.sub continuous_id))
  · exact IsCompact.of_isClosed_subset φ_hasCompactSupport (isClosed_tsupport _)
      tsupport_mul_subset_left

/-- The mollified profiles still represent the target. The key point is that shifting
the first coordinate by `y` shifts every ridge argument by exactly `y`, while leaving
the target `x₁ ^ 2` unchanged. -/
theorem smooth_repr {m : ℕ} {t : Fin m → ℝ} {g : Fin m → ℝ → ℝ}
    (hg : ∀ k, Continuous (g k))
    (hF : ∀ x : Fin 3 → ℝ, Aliev2026.target x = ∑ k, g k (Aliev2026.ridgeArg (t k) x))
    (x : Fin 3 → ℝ) :
    Aliev2026.target x = ∑ k, smooth (g k) (Aliev2026.ridgeArg (t k) x) := by
  have hshift : ∀ (k : Fin m) (y : ℝ),
      Aliev2026.ridgeArg (t k) x - y =
        Aliev2026.ridgeArg (t k) (x - y • ![1, 0, 0]) := by
    intro k y
    simp only [Aliev2026.ridgeArg, Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      smul_eq_mul, mul_zero, mul_one, sub_zero]
    ring
  have htarget : ∀ y : ℝ, Aliev2026.target (x - y • ![1, 0, 0]) = Aliev2026.target x := by
    intro y
    simp only [Aliev2026.target, Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, mul_zero, sub_zero]
  calc Aliev2026.target x
      = ∫ y : ℝ, φ y * Aliev2026.target (x - y • ![1, 0, 0]) ∂volume := by
        have hconst : (∫ y : ℝ, φ y * Aliev2026.target (x - y • ![1, 0, 0]) ∂volume) =
            ∫ y : ℝ, φ y * Aliev2026.target x ∂volume := by
          apply integral_congr_ae
          refine Filter.Eventually.of_forall fun y => ?_
          show φ y * Aliev2026.target (x - y • ![1, 0, 0]) = φ y * Aliev2026.target x
          rw [htarget y]
        rw [hconst, integral_mul_const, φ_integral, one_mul]
    _ = ∫ y : ℝ, φ y * (∑ k, g k (Aliev2026.ridgeArg (t k) x - y)) ∂volume := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun y => ?_
        show φ y * Aliev2026.target (x - y • ![1, 0, 0]) =
          φ y * (∑ k, g k (Aliev2026.ridgeArg (t k) x - y))
        rw [hF (x - y • ![1, 0, 0])]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [hshift k y]
    _ = ∫ y : ℝ, ∑ k, φ y * g k (Aliev2026.ridgeArg (t k) x - y) ∂volume := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun y => ?_
        show φ y * (∑ k, g k (Aliev2026.ridgeArg (t k) x - y)) =
          ∑ k, φ y * g k (Aliev2026.ridgeArg (t k) x - y)
        rw [Finset.mul_sum]
    _ = ∑ k, ∫ y : ℝ, φ y * g k (Aliev2026.ridgeArg (t k) x - y) ∂volume :=
        integral_finsetSum _ fun k _ => integrable_φ_mul (hg k) _
    _ = ∑ k, smooth (g k) (Aliev2026.ridgeArg (t k) x) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [smooth_apply]

/-- No representation with `C ^ 2` profiles: differentiate twice along rays through
the origin and compare the coefficients of the resulting quadratic identity. -/
theorem smooth_impossible {m : ℕ} (t : Fin m → ℝ) (g : Fin m → ℝ → ℝ)
    (hg : ∀ k, ContDiff ℝ 2 (g k))
    (hF : ∀ x : Fin 3 → ℝ, Aliev2026.target x = ∑ k, g k (Aliev2026.ridgeArg (t k) x)) :
    False := by
  have hgd : ∀ k, Differentiable ℝ (g k) :=
    fun k => (hg k).differentiable (by norm_num)
  have hgdd : ∀ k, Differentiable ℝ (deriv (g k)) :=
    fun k => (hg k).differentiable_deriv_two
  set c : Fin m → ℝ := fun k => deriv (deriv (g k)) 0 with hc
  have key : ∀ x : Fin 3 → ℝ,
      ∑ k, c k * (Aliev2026.ridgeArg (t k) x) ^ 2 = 2 * (x 1) ^ 2 := by
    intro x
    set r : Fin m → ℝ := fun k => Aliev2026.ridgeArg (t k) x with hr
    have hfun : (fun s : ℝ => ∑ k, g k (r k * s)) = (fun s : ℝ => (x 1) ^ 2 * s ^ 2) := by
      funext s
      have h := hF (s • x)
      have hscale : ∀ k, Aliev2026.ridgeArg (t k) (s • x) = r k * s := by
        intro k
        simp only [hr, Aliev2026.ridgeArg, Pi.smul_apply, smul_eq_mul]
        ring
      simp only [Aliev2026.target, Pi.smul_apply, smul_eq_mul] at h
      have hsum : (∑ k, g k (r k * s)) =
          ∑ k, g k (Aliev2026.ridgeArg (t k) (s • x)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hscale k]
      rw [hsum, ← h]
      ring
    have hderiv1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ∑ k, g k (r k * s))
        (∑ k, r k * deriv (g k) (r k * s)) s := by
      intro s
      apply HasDerivAt.fun_sum
      intro k _
      have h1 := hasDerivAt_const_mul (r k) (x := s)
      have h2 := ((hgd k).differentiableAt).hasDerivAt.comp s h1
      have hval : deriv (g k) (r k * s) * r k = r k * deriv (g k) (r k * s) :=
        mul_comm _ _
      rw [hval] at h2
      simpa only [Function.comp_def] using h2
    have hderiv1fun : deriv (fun s : ℝ => ∑ k, g k (r k * s)) =
        fun s : ℝ => ∑ k, r k * deriv (g k) (r k * s) :=
      funext fun s => (hderiv1 s).deriv
    have hderiv2 : HasDerivAt (fun s : ℝ => ∑ k, r k * deriv (g k) (r k * s))
        (∑ k, c k * (r k) ^ 2) 0 := by
      apply HasDerivAt.fun_sum
      intro k _
      have h1 := hasDerivAt_const_mul (r k) (x := (0 : ℝ))
      have h2 := ((hgdd k).differentiableAt).hasDerivAt.comp (0 : ℝ) h1
      have h3 := h2.const_mul (r k)
      simp only [mul_zero] at h3
      have hval : r k * (deriv (deriv (g k)) 0 * r k) = c k * (r k) ^ 2 := by
        show r k * (deriv (deriv (g k)) 0 * r k) = deriv (deriv (g k)) 0 * (r k) ^ 2
        ring
      rw [hval] at h3
      simpa only [Function.comp_def] using h3
    have hrhsderiv1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (x 1) ^ 2 * s ^ 2)
        (2 * (x 1) ^ 2 * s) s := by
      intro s
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have h2 := h1.const_mul ((x 1) ^ 2)
      have hval : (x 1) ^ 2 * (2 * s) = 2 * (x 1) ^ 2 * s := by ring
      rw [hval] at h2
      exact h2
    have hrhsderiv1fun : deriv (fun s : ℝ => (x 1) ^ 2 * s ^ 2) =
        fun s : ℝ => 2 * (x 1) ^ 2 * s :=
      funext fun s => (hrhsderiv1 s).deriv
    have hrhsderiv2 : HasDerivAt (fun s : ℝ => 2 * (x 1) ^ 2 * s) (2 * (x 1) ^ 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * (x 1) ^ 2)
    have h2 := congrFun (congrArg deriv (congrArg deriv hfun)) 0
    rw [hderiv1fun, hrhsderiv1fun] at h2
    rw [hderiv2.deriv, hrhsderiv2.deriv] at h2
    exact h2
  have h1 := key ![1, 0, 0]
  have h2 := key ![0, 0, 1]
  have h3 := key ![1, 0, 1]
  have h4 := key ![0, 1, 0]
  simp only [Aliev2026.ridgeArg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, add_zero, zero_add] at h1 h2 h3 h4
  have e : ∑ k, c k * (1 + t k ^ 2) ^ 2 =
      ∑ k, c k * 1 ^ 2 + 2 * ∑ k, c k * t k ^ 2 +
        ∑ k, c k * (t k ^ 2) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  norm_num at h1 h2 h4
  have h2' : ∑ k, c k * (t k ^ 2) ^ 2 = 0 := h2
  rw [e, h2'] at h3
  simp only [one_pow, mul_one] at h3
  norm_num at h1 h3 h4
  linarith [h3]

end Aliev2026SmoothAux

theorem solution {m : ℕ} (t : Fin m → ℝ) :
    ¬ Aliev2026.IsRidgeSum t Continuous Aliev2026.target := by
  rintro ⟨g, hg, hF⟩
  exact Aliev2026SmoothAux.smooth_impossible t
    (fun k => Aliev2026SmoothAux.smooth (g k))
    (fun k => Aliev2026SmoothAux.smooth_contDiff (hg k))
    (fun x => Aliev2026SmoothAux.smooth_repr hg hF x)
