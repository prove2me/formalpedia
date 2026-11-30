-- Prove2me | solution 1 for AccelMM.BTMap.Supplement.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:39.772366+00:00
-- url     : https://prove2.me/submissions/4a4eee4c-afbe-4e1d-88e7-083e5ecdff79

import Mathlib
import Definitions.hex_d1.hex_b6.Def_AccelMM_BTMap_Framework

open AccelMM
open AccelMM.BTMap

/-- Theorem 4.1, arXiv:1901.00150v3, p. 11 (corrected): a Π-transformed GD step.
The virtual gradient point `x - (1/μ) ∇f(x)` is assumed to lie in `X`; without it the
printed theorem is false (see the Formalization Note). -/
theorem solution {n : ℕ} (f : E n → ℝ) (Pi : E n → E n)
    (X : Set (E n)) (d : E n) (μ γ : ℝ) (xstar x xnext : E n)
    (hμ : 0 < μ) (hγ : 0 < γ)
    (hX : Convex ℝ X) (hxstarX : xstar ∈ X)
    (hmin : ∀ z, f xstar ≤ f z)
    (hf : ∀ u ∈ X, DifferentiableAt ℝ f u)
    (hF1 : SmoothOn f X μ)
    (hF2 : PLOn f (X0 f X d) γ xstar)
    (hP1 : ∀ u, f (Pi u) ≤ f u)
    (hstep : xnext = Pi (x - (1 / μ) • gradient f x))
    (hx : x ∈ X0 f X d) (hxnext : xnext ∈ X0 f X d)
    (hvirtual : x - (1 / μ) • gradient f x ∈ X) :
    f xnext - f xstar ≤ (1 - γ / μ) * (f x - f xstar) := by
      set g := gradient f x with hg
      set y := x - (1 / μ) • g with hy
      have hxX : x ∈ X := hx.1
      set v := y - x with hv
      have hvg : v = -((1 / μ) • g) := by rw [hv, hy]; abel
      have hmem : ∀ t ∈ Set.Icc (0:ℝ) 1, x + t • v ∈ X := fun t ht =>
        hX.add_smul_sub_mem hxX hvirtual ht
      let φ : ℝ → ℝ := fun t => f (x + t • v) - t * inner ℝ g v - μ / 2 * t ^ 2 * ‖v‖ ^ 2
      have hderiv : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt φ
          (inner ℝ (gradient f (x + t • v)) v - inner ℝ g v - μ * t * ‖v‖ ^ 2) t := by
        intro t ht
        have h1 : HasFDerivAt f (InnerProductSpace.toDual ℝ (E n) (gradient f (x + t • v)))
            (x + t • v) := (hf _ (hmem t ht)).hasGradientAt.hasFDerivAt
        have h2 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
          simpa using ((hasDerivAt_id t).smul_const v).const_add x
        have h3 := h1.comp_hasDerivAt t h2
        have h4 : HasDerivAt (fun s : ℝ => s * inner ℝ g v) (inner ℝ g v) t := by
          simpa using (hasDerivAt_id t).mul_const (inner ℝ g v)
        have h5 : HasDerivAt (fun s : ℝ => μ / 2 * s ^ 2 * ‖v‖ ^ 2) (μ * t * ‖v‖ ^ 2) t := by
          have := (((hasDerivAt_id t).pow 2).const_mul (μ / 2)).mul_const (‖v‖ ^ 2)
          exact this.congr_deriv (by simp only [id]; rw [show (2:ℕ) - 1 = 1 from rfl]; push_cast; ring)
        have := (h3.sub h4).sub h5
        exact this.congr_deriv (by rw [InnerProductSpace.toDual_apply_apply])
      have hcont : ContinuousOn φ (Set.Icc 0 1) := fun t ht =>
        (hderiv t ht).continuousAt.continuousWithinAt
      have hanti : AntitoneOn φ (Set.Icc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht' := Set.Ioo_subset_Icc_self ht
          rw [(hderiv t ht').deriv]
          have hL := hF1 _ (hmem t ht') x hxX
          have e : x + t • v - x = t • v := by abel
          rw [e, norm_smul, Real.norm_of_nonneg ht.1.le] at hL
          have hi : inner ℝ (gradient f (x + t • v)) v - inner ℝ g v
              = inner ℝ (gradient f (x + t • v) - g) v := by rw [inner_sub_left]
          have hcs := real_inner_le_norm (gradient f (x + t • v) - g) v
          have : ‖gradient f (x + t • v) - g‖ * ‖v‖ ≤ μ * (t * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right hL (norm_nonneg _)
          nlinarith
      have hφ := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
      simp only [φ] at hφ
      have hxv : x + (1:ℝ) • v = y := by rw [one_smul, hv]; abel
      rw [hxv] at hφ
      simp at hφ
      have hin : inner ℝ g v = -(1 / μ) * ‖g‖ ^ 2 := by
        rw [hvg, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
      have hnv : ‖v‖ ^ 2 = (1 / μ) ^ 2 * ‖g‖ ^ 2 := by
        rw [hvg, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
      have hdesc : f y ≤ f x - ‖g‖ ^ 2 / (2 * μ) := by
        rw [hin, hnv] at hφ
        have : f y ≤ f x - (1 / μ) * ‖g‖ ^ 2 + μ / 2 * ((1 / μ) ^ 2 * ‖g‖ ^ 2) := by linarith
        have e : f x - (1 / μ) * ‖g‖ ^ 2 + μ / 2 * ((1 / μ) ^ 2 * ‖g‖ ^ 2)
            = f x - ‖g‖ ^ 2 / (2 * μ) := by field_simp; ring
        linarith
      have hnext : f xnext ≤ f y := by rw [hstep]; exact hP1 _
      have hpl := hF2 x hx
      rw [← hg] at hpl
      have hpl' : 2 * γ * (f x - f xstar) ≤ ‖g‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hpl (by positivity : (0:ℝ) ≤ 2 * γ)
        have e : 2 * γ * (1 / (2 * γ) * ‖g‖ ^ 2) = ‖g‖ ^ 2 := by field_simp
        linarith
      have key : γ / μ * (f x - f xstar) ≤ ‖g‖ ^ 2 / (2 * μ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hμ (by positivity)]
        nlinarith
      have e : (1 - γ / μ) * (f x - f xstar) = f x - f xstar - γ / μ * (f x - f xstar) := by ring
      rw [e]
      linarith
