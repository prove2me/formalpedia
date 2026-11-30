-- Prove2me | solution 1 for AccelMM.BTMap.Supplement.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:26:34.456057+00:00
-- url     : https://prove2.me/submissions/311063f5-2fc7-4dcc-86df-a0647d70f716

import Mathlib
import Definitions.hex_d1.hex_b6.Def_AccelMM_BTMap_Framework

open AccelMM
open AccelMM.BTMap

/-- Theorem 3.1, arXiv:1901.00150v3, p. 7: a local-domain GD step. -/
theorem solution {n : ℕ} (f : E n → ℝ)
    (Xμ Xγ : Set (E n)) (μ γ : ℝ) (xstar x xnext : E n)
    (hμ : 0 < μ) (hγ : 0 < γ)
    (hf : ∀ u ∈ Xμ, DifferentiableAt ℝ f u)
    (hconv : ConvexOn ℝ Xμ f)
    (hsmooth : SmoothOn f Xμ μ)
    (hsub : Xγ ⊆ Xμ)
    (hPL : PLOn f Xγ γ xstar)
    (hxstar : xstar ∈ Xγ)
    (hmin : ∀ z, f xstar ≤ f z)
    (hx : x ∈ Xγ)
    (hstep : xnext = x - (1 / μ) • gradient f x)
    (hxnext : xnext ∈ Xμ) :
    f xnext - f xstar ≤ (1 - γ / μ) * (f x - f xstar) := by
      classical
      set g := gradient f x with hg
      set d : E n := -(1/μ) • g with hd
      have hxμ : x ∈ Xμ := hsub hx
      have hxn : xnext = x + d := by
        rw [hstep, hd, neg_smul, sub_eq_add_neg]
      have hseg : ∀ t ∈ Set.Icc (0:ℝ) 1, x + t • d ∈ Xμ := by
        intro t ht
        have := hconv.1 hxμ hxnext (sub_nonneg.2 ht.2) ht.1 (by ring : (1 - t) + t = 1)
        convert this using 1
        rw [hxn, smul_add, sub_smul, one_smul]
        abel
      have hderiv : ∀ t ∈ Set.Icc (0:ℝ) 1,
          HasDerivAt (fun s : ℝ => f (x + s • d)) (inner ℝ (gradient f (x + t • d)) d) t := by
        intro t ht
        have h1 := (hf _ (hseg t ht)).hasGradientAt.hasFDerivAt
        have h2 : HasDerivAt (fun s : ℝ => x + s • d) d t := by
          simpa using ((hasDerivAt_id t).smul_const d).const_add x
        have := h1.comp_hasDerivAt t h2
        exact this.congr_deriv (by simp)
      let φ : ℝ → ℝ := fun s => f (x + s • d) - s * inner ℝ g d - μ / 2 * s ^ 2 * ‖d‖ ^ 2
      have hφd : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt φ
          (inner ℝ (gradient f (x + t • d)) d - inner ℝ g d - μ * t * ‖d‖ ^ 2) t := by
        intro t ht
        have := ((hderiv t ht).sub ((hasDerivAt_id t).mul_const (inner ℝ g d))).sub
          (((hasDerivAt_pow 2 t).const_mul (μ/2)).mul_const (‖d‖^2))
        exact this.congr_deriv (by simp only [one_mul, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]; ring)
      have hanti : AntitoneOn φ (Set.Icc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        · intro t ht; exact (hφd t ht).continuousAt.continuousWithinAt
        · rw [interior_Icc]; intro t ht
          exact (hφd t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro t ht
          have ht' := Set.Ioo_subset_Icc_self ht
          rw [(hφd t ht').deriv]
          have hin : inner ℝ (gradient f (x + t • d)) d - inner ℝ g d
              = inner ℝ (gradient f (x + t • d) - g) d := (inner_sub_left _ _ _).symm
          have hcs := real_inner_le_norm (gradient f (x + t • d) - g) d
          have hL := hsmooth _ (hseg t ht') x hxμ
          have hn : ‖x + t • d - x‖ = t * ‖d‖ := by
            simp [norm_smul, abs_of_nonneg ht.1.le]
          rw [hn] at hL
          have := mul_le_mul_of_nonneg_right hL (norm_nonneg d)
          nlinarith
      have h01 := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
      simp only [φ, zero_smul, add_zero, one_smul, zero_mul, sub_zero, one_pow, mul_one] at h01
      rw [← hxn] at h01
      have hgd : inner ℝ g d = -(1/μ) * ‖g‖ ^ 2 := by
        rw [hd, inner_smul_right, real_inner_self_eq_norm_sq]
      have hdd : ‖d‖ ^ 2 = (1/μ) ^ 2 * ‖g‖ ^ 2 := by
        rw [hd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
      rw [hgd, hdd] at h01
      have hP := hPL x hx
      rw [← hg] at hP
      set G := ‖g‖ ^ 2
      set a := f x - f xstar
      have hG : 2 * γ * a ≤ G := by
        have : 1 / (2 * γ) * G = G / (2 * γ) := by ring
        rw [this, le_div_iff₀ (by positivity)] at hP
        linarith
      have h1 : f xnext ≤ f x - G / (2 * μ) := by
        have : -(-(1 / μ) * G) - μ / 2 * ((1 / μ) ^ 2 * G) = G / (2 * μ) := by
          field_simp; ring
        linarith
      have h2 : γ / μ * a ≤ G / (2 * μ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hμ (by positivity)]
        nlinarith
      nlinarith
