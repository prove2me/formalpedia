-- Prove2me | solution 1 for LeeYangGap.SpectralGap.logPartition_ray
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:19:11.655158+00:00
-- url     : https://prove2.me/submissions/65c4f527-58ea-4f28-895f-e7a32350ca39

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

namespace LRAux

/-- entrywise differentiability of a matrix-valued function -/
def EntDiff {ι : Type*} (A : ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ i j, Differentiable ℂ (fun u => A u i j)

lemma entDiff_mul {ι : Type*} [Fintype ι] {A B : ℂ → Matrix ι ι ℂ}
    (hA : EntDiff A) (hB : EntDiff B) : EntDiff (fun u => A u * B u) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum (fun k _ => (hA i k).mul (hB k j))

lemma entDiff_const {ι : Type*} (A : Matrix ι ι ℂ) : EntDiff (fun _ : ℂ => A) :=
  fun _ _ => differentiable_const _

lemma entDiff_one {ι : Type*} [DecidableEq ι] : EntDiff (fun _ : ℂ => (1 : Matrix ι ι ℂ)) :=
  entDiff_const 1

lemma entDiff_listProd {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (M : ℕ) (f : Fin M → ℂ → Matrix ι ι ℂ), (∀ m, EntDiff (f m)) →
      EntDiff (fun u => (List.ofFn (fun m => f m u)).prod)
  | 0, f, _ => by simpa using (entDiff_one (ι := ι))
  | M + 1, f, hf => by
    have h := entDiff_listProd M (fun m => f m.succ) (fun m => hf m.succ)
    have := entDiff_mul (hf 0) h
    simpa [List.ofFn_succ, List.prod_cons] using this

lemma trotterPartition_ray_differentiable {n : ℕ} (B : System n) (β : ℝ) (M : ℕ)
    (y : LayerVariables n M) :
    Differentiable ℂ (fun u : ℂ => trotterPartition B β M (fun l => u * y l)) := by
  unfold trotterPartition
  simp only
  have hD : ∀ m : Fin M, EntDiff (fun u : ℂ =>
      layerL B (stepSize β M) * layerD (fun l => u * y l) m * (layerL B (stepSize β M))ᴴ) := by
    intro m
    refine entDiff_mul (entDiff_mul (entDiff_const _) ?_) (entDiff_const _)
    intro i j
    unfold layerD
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact Differentiable.fun_finsetProd (fun k _ =>
        ((differentiable_id.mul (differentiable_const _))).pow _)
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact differentiable_const _
  have hP := entDiff_listProd M _ hD
  simp only [Matrix.trace]
  exact Differentiable.fun_sum (fun i _ => hP i i)


lemma logPartition_ray_formula {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) (y : LayerVariables n M)
    (z : ℂ) :
    logPartition B β M (fun l => z * y l) =
      (Real.log (trotterPartition B β M 0).re : ℂ) +
        ∫ t : ℝ in (0)..1,
          deriv (fun u : ℂ => trotterPartition B β M (fun l => u * y l)) ((t : ℂ) * z) /
            trotterPartition B β M (fun l => ((t : ℂ) * z) * y l) * z := by
  set p : ℂ → ℂ := fun u => trotterPartition B β M (fun l => u * y l) with hp_def
  have hp : Differentiable ℂ p := trotterPartition_ray_differentiable B β M y
  unfold logPartition
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only
  have e1 : (fun w : ℂ => trotterPartition B β M (fun l => w * (z * y l))) =
      fun w => p (w * z) := by
    funext w; simp only [hp_def]; congr 1; funext l; ring
  have e2 : (fun l => (t : ℂ) * (z * y l)) = fun l => ((t : ℂ) * z) * y l := by
    funext l; ring
  rw [e1, e2]
  have hd : HasDerivAt (fun w => p (w * z)) (deriv p ((t : ℂ) * z) * z) (t : ℂ) := by
    exact (hp ((t : ℂ) * z)).hasDerivAt.comp (t : ℂ) (hasDerivAt_mul_const z)
  rw [hd.deriv]
  ring

end LRAux

open LRAux in
theorem solution {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) (y : LayerVariables n M)
    (R : ℝ) (hZ : ∀ z : ℂ, ‖z‖ < R → trotterPartition B β M (fun l => z * y l) ≠ 0)
    (h0re : 0 < (trotterPartition B β M 0).re) (h0im : (trotterPartition B β M 0).im = 0) :
    DifferentiableOn ℂ (fun z : ℂ => logPartition B β M (fun l => z * y l)) (Metric.ball 0 R) ∧
    ∀ z : ℂ, ‖z‖ < R →
      Complex.exp (logPartition B β M (fun l => z * y l)) =
        trotterPartition B β M (fun l => z * y l) := by
  set p : ℂ → ℂ := fun u => trotterPartition B β M (fun l => u * y l) with hp_def
  have hp : Differentiable ℂ p := trotterPartition_ray_differentiable B β M y
  have hpne : ∀ u ∈ Metric.ball (0 : ℂ) R, p u ≠ 0 := fun u hu =>
    hZ u (by simpa using hu)
  have hp0 : p 0 = trotterPartition B β M 0 := by
    simp only [hp_def]; congr 1; funext l; simp
  set f : ℂ → ℂ := fun u => deriv p u / p u with hf_def
  have hfd : DifferentiableOn ℂ f (Metric.ball 0 R) :=
    (hp.differentiableOn.deriv isOpen_univ).mono (Set.subset_univ _) |>.div
      hp.differentiableOn hpne
  obtain ⟨F, hF⟩ := hfd.isExactOn_ball
  set c : ℂ := (Real.log (trotterPartition B β M 0).re : ℂ)
  -- the formula on the ball
  have key : ∀ z ∈ Metric.ball (0 : ℂ) R,
      logPartition B β M (fun l => z * y l) = c + (F z - F 0) := by
    intro z hz
    rw [logPartition_ray_formula]
    congr 1
    have hseg : ∀ t : ℝ, t ∈ Set.uIcc (0 : ℝ) 1 → (t : ℂ) * z ∈ Metric.ball (0 : ℂ) R := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
        _ < R := by simpa using hz
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => F ((s : ℂ) * z)) (f ((t : ℂ) * z) * z) t := by
      intro t ht
      have h1 := (hF _ (hseg t ht)).comp (t : ℂ) (hasDerivAt_mul_const z)
      have h2 := h1.comp_ofReal
      simpa [Function.comp] using h2
    have hcont : ContinuousOn (fun t : ℝ => f ((t : ℂ) * z) * z) (Set.uIcc 0 1) := by
      apply ContinuousOn.mul _ continuousOn_const
      refine hfd.continuousOn.comp (by fun_prop) ?_
      intro t ht; exact hseg t ht
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul] at this
    rw [← this]
  by_cases hR : R ≤ 0
  · have hempty : Metric.ball (0 : ℂ) R = ∅ := Metric.ball_eq_empty.2 hR
    refine ⟨by rw [hempty]; exact differentiableOn_empty, fun z hz => ?_⟩
    exact absurd (lt_of_le_of_lt (norm_nonneg z) hz) (not_lt.2 hR)
  push Not at hR
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR
  set Λ : ℂ → ℂ := fun z => c + (F z - F 0) with hΛ
  have hΛd : ∀ z ∈ Metric.ball (0 : ℂ) R, HasDerivAt Λ (f z) z := by
    intro z hz
    have := ((hF z hz).sub_const (F 0)).const_add c
    simpa [hΛ] using this
  refine ⟨?_, ?_⟩
  · refine DifferentiableOn.congr (f := Λ) ?_ (fun z hz => key z hz)
    exact fun z hz => (hΛd z hz).differentiableAt.differentiableWithinAt
  · intro z hz
    have hz' : z ∈ Metric.ball (0 : ℂ) R := by simpa using hz
    rw [key z hz']
    -- G = p * exp(-Λ) is constant
    set G : ℂ → ℂ := fun u => p u * Complex.exp (-Λ u) with hG
    have hGd : ∀ u ∈ Metric.ball (0 : ℂ) R, HasDerivAt G 0 u := by
      intro u hu
      have h1 := (hp u).hasDerivAt.mul ((hΛd u hu).neg.cexp)
      refine h1.congr_deriv ?_
      have hpu := hpne u hu
      simp only [hf_def]
      field_simp
      ring
    have hGc := (Metric.isOpen_ball).is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun u hu => (hGd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hGd u hu).deriv) hz' h0ball
    have hG0 : G 0 = 1 := by
      simp only [hG, hΛ, sub_self, add_zero, hp0]
      have hre : (trotterPartition B β M 0) = ((trotterPartition B β M 0).re : ℂ) := by
        apply Complex.ext <;> simp [h0im]
      rw [Complex.exp_neg, show c = (Real.log (trotterPartition B β M 0).re : ℂ) from rfl,
        ← Complex.ofReal_exp, Real.exp_log h0re]
      rw [← hre]
      exact mul_inv_cancel₀ (by
        intro h; rw [h] at h0re; simp at h0re)
    have hGz : p z * Complex.exp (-Λ z) = 1 := by
      exact hGc.trans hG0
    have : Complex.exp (Λ z) = p z := by
      have hne := Complex.exp_ne_zero (-Λ z)
      rw [Complex.exp_neg] at hGz
      field_simp at hGz
      exact hGz.symm
    simpa [hΛ, hp_def] using this
