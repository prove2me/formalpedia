-- Prove2me | solution 1 for CortildKetels2026.gd_step_of_with_eta
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:54:09.933375+00:00
-- url     : https://prove2.me/submissions/fc832b53-3978-40fa-8117-34f323a1ebd4

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace Gradient
open CortildKetels2026

namespace CortildKetels2026

theorem line_hasDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (hf : Differentiable ℝ f) (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • d)) ⟪∇ f (x + t • d), d⟫ t := by
  have hg : HasGradientAt f (∇ f (x + t • d)) (x + t • d) := (hf _).hasGradientAt
  have hF := (hasGradientAt_iff_hasFDerivAt.1 hg)
  have hl : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have := hF.comp_hasDerivAt t hl
  exact this

theorem descent_lemma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : ℝ) (hf : LSmooth L f) (x y : E) :
    f y ≤ f x + ⟪∇ f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  set d := y - x with hd
  let φ : ℝ → ℝ := fun t => f (x + t • d) - L / 2 * ‖d‖ ^ 2 * t ^ 2 - t * ⟪∇ f x, d⟫
  have hφd : ∀ t, HasDerivAt φ (⟪∇ f (x + t • d), d⟫ - L * t * ‖d‖ ^ 2 - ⟪∇ f x, d⟫) t := by
    intro t
    have h1 := line_hasDerivAt f hf.1 x d t
    have h2 : HasDerivAt (fun t : ℝ => L / 2 * ‖d‖ ^ 2 * t ^ 2) (L * t * ‖d‖ ^ 2) t :=
      ((hasDerivAt_pow 2 t).const_mul (L / 2 * ‖d‖ ^ 2)).congr_deriv (by push_cast; ring)
    have h3 : HasDerivAt (fun t : ℝ => t * ⟪∇ f x, d⟫) ⟪∇ f x, d⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪∇ f x, d⟫
    exact (h1.sub h2).sub h3
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (fun t _ => (hφd t).continuousAt.continuousWithinAt)
    · exact (fun t _ => (hφd t).differentiableAt.differentiableWithinAt)
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hφd t).deriv]
      have hlip := hf.2 (x + t • d) x
      have hcs := real_inner_le_norm (∇ f (x + t • d) - ∇ f x) d
      rw [inner_sub_left] at hcs
      have hn : ‖x + t • d - x‖ = t * ‖d‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      rw [hn] at hlip
      have := mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
      nlinarith
  have h01 := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [φ, zero_smul, add_zero, one_smul, one_pow, mul_one, zero_mul, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, one_mul] at h01
  rw [hd, add_sub_cancel] at h01
  linarith

theorem psi_concave {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : ℝ) (hf : LSmooth L f) (x : E) :
    ConcaveOn ℝ Set.univ fun s : ℝ => f (x - s • ∇ f x) - L * s ^ 2 / 2 * ‖∇ f x‖ ^ 2 := by
  set v := ∇ f x with hv
  have hfun : (fun s : ℝ => f (x - s • v) - L * s ^ 2 / 2 * ‖v‖ ^ 2)
      = fun s : ℝ => f (x - s • v) - L / 2 * ‖v‖ ^ 2 * s ^ 2 := by
    funext s; ring
  rw [hfun]
  have hφd : ∀ t, HasDerivAt (fun s : ℝ => f (x - s • v) - L / 2 * ‖v‖ ^ 2 * s ^ 2)
      (⟪∇ f (x + t • (-v)), -v⟫ - L * t * ‖v‖ ^ 2) t := by
    intro t
    have h1 := line_hasDerivAt f hf.1 x (-v) t
    have h2 : HasDerivAt (fun t : ℝ => L / 2 * ‖v‖ ^ 2 * t ^ 2) (L * t * ‖v‖ ^ 2) t :=
      ((hasDerivAt_pow 2 t).const_mul (L / 2 * ‖v‖ ^ 2)).congr_deriv (by push_cast; ring)
    have := h1.sub h2
    simp only [smul_neg, ← sub_eq_add_neg] at this ⊢
    exact this
  apply AntitoneOn.concaveOn_of_deriv convex_univ
  · exact fun t _ => (hφd t).continuousAt.continuousWithinAt
  · exact fun t _ => (hφd t).differentiableAt.differentiableWithinAt
  · intro s _ t _ hst
    simp only [(hφd s).deriv, (hφd t).deriv]
    have hlip := hf.2 (x + s • (-v)) (x + t • (-v))
    have hcs := real_inner_le_norm (∇ f (x + s • (-v)) - ∇ f (x + t • (-v))) v
    rw [inner_sub_left] at hcs
    have hn : ‖x + s • (-v) - (x + t • (-v))‖ = (t - s) * ‖v‖ := by
      rw [show x + s • (-v) - (x + t • (-v)) = (t - s) • v by
        simp only [smul_neg, sub_smul]; abel]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [hn] at hlip
    have := mul_le_mul_of_nonneg_right hlip (norm_nonneg v)
    simp only [inner_neg_right]
    nlinarith

theorem grad_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : ℝ) (hL : 0 < L) (hf : LSmooth L f) (hb : BddBelow (Set.range f)) (x : E) :
    ‖∇ f x‖ ^ 2 ≤ 2 * L * (f x - ⨅ y, f y) := by
  have h := descent_lemma f L hf x (x - (1 / L) • ∇ f x)
  have hinf : (⨅ y, f y) ≤ f (x - (1 / L) • ∇ f x) := ciInf_le hb _
  rw [show x - (1 / L) • ∇ f x - x = -((1 / L) • ∇ f x) by abel, inner_neg_right, norm_neg,
    inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at h
  have : 1 / L * ‖∇ f x‖ ^ 2 - L / 2 * (1 / L * ‖∇ f x‖) ^ 2 = ‖∇ f x‖ ^ 2 / (2 * L) := by
    field_simp; ring
  have h2 : ‖∇ f x‖ ^ 2 / (2 * L) ≤ f x - ⨅ y, f y := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at h2

theorem gd_alg_large (L μ γ D g2 F0 F1 Fg I : ℝ) (hL : 0 < L)
    (hγ1 : 1 / L < γ) (hD : D = F0 - I)
    (conc : (1 - 1 / (γ * L)) * F0 + 1 / (γ * L) * (Fg - L * γ ^ 2 / 2 * g2)
      ≤ F1 - L * (1 / L) ^ 2 / 2 * g2)
    (heta : F1 - I ≤ (1 - 1 / L * μ) * (D - 1 / L / 2 * g2)) :
    Fg - I ≤ (1 - γ * μ) * D + γ / 2 * (L * γ - 2 + μ / L) * g2 := by
  have hγL : 1 < γ * L := by rwa [div_lt_iff₀ hL] at hγ1
  have hγ : 0 < γ := lt_trans (by positivity) hγ1
  have hpos : 0 < γ * L := by positivity
  have hc := mul_le_mul_of_nonneg_left conc hpos.le
  have e1 : γ * L * ((1 - 1 / (γ * L)) * F0 + 1 / (γ * L) * (Fg - L * γ ^ 2 / 2 * g2))
      = (γ * L - 1) * F0 + (Fg - L * γ ^ 2 / 2 * g2) := by field_simp
  have e2 : γ * L * (F1 - L * (1 / L) ^ 2 / 2 * g2) = γ * L * F1 - γ / 2 * g2 := by field_simp
  rw [e1, e2] at hc
  have h3 := mul_le_mul_of_nonneg_left heta hpos.le
  have e3 : γ * L * ((1 - 1 / L * μ) * (D - 1 / L / 2 * g2))
      = (γ * L - γ * μ) * D - γ / 2 * (1 - μ / L) * g2 := by field_simp
  rw [e3] at h3
  nlinarith

theorem gd_step_of_with_eta_arch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ γ : ℝ) (hf : LSmooth L f) (hPL : PLIneq μ f)
    (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ) (hγL : γ < 2 / L) (x : E)
    (heta : f (x - min γ (1 / L) • ∇ f x) - (⨅ y, f y)
      ≤ (1 - min γ (1 / L) * μ) * (f x - (⨅ y, f y) - min γ (1 / L) / 2 * ‖∇ f x‖ ^ 2)) :
    f (x - γ • ∇ f x) - (⨅ y, f y) ≤ gdRate L μ γ * (f x - ⨅ y, f y) := by
  have hL : 0 < L := hμ.trans hμL
  have hb := hPL.1
  have hD0 : 0 ≤ f x - ⨅ y, f y := sub_nonneg.2 (ciInf_le hb x)
  have hPLx : 2 * μ * (f x - ⨅ y, f y) ≤ ‖∇ f x‖ ^ 2 := by
    have := hPL.2 x; rw [le_div_iff₀ (by positivity)] at this; linarith
  have hgL : ‖∇ f x‖ ^ 2 ≤ 2 * L * (f x - ⨅ y, f y) := grad_sq_le f L hL hf hb x
  have hγL2 : γ * L < 2 := by rwa [lt_div_iff₀ hL] at hγL
  by_cases h1 : γ ≤ 1 / L
  · rw [min_eq_left h1] at heta
    have hγL1 : γ * L ≤ 1 := by rwa [le_div_iff₀ hL] at h1
    have hr : gdRate L μ γ = (1 - γ * μ) ^ 2 := by unfold gdRate; rw [if_pos hγL1]
    rw [hr]
    have hgm : γ * μ ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hPLx (show 0 ≤ (1 - γ * μ) * γ by nlinarith)]
  · push Not at h1
    rw [min_eq_right h1.le] at heta
    have hγL1 : ¬ γ * L ≤ 1 := by rw [← le_div_iff₀ hL]; exact not_le.2 h1
    have hθ0 : 0 ≤ 1 / (γ * L) := by positivity
    have hθ1 : 1 / (γ * L) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have conc := (psi_concave f L hf x).2 (Set.mem_univ 0) (Set.mem_univ γ)
      (sub_nonneg.2 hθ1) hθ0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, zero_smul, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at conc
    have hpt : 1 / (γ * L) * γ = 1 / L := by field_simp
    rw [hpt] at conc
    have himp := gd_alg_large L μ γ (f x - ⨅ y, f y) (‖∇ f x‖ ^ 2) (f x)
      (f (x - (1 / L) • ∇ f x)) (f (x - γ • ∇ f x)) (⨅ y, f y) hL h1 rfl
      (by simpa [mul_comm, mul_assoc, mul_left_comm] using conc) heta
    unfold gdRate
    rw [if_neg hγL1]
    split_ifs with h2
    · have hc : L * γ - 2 + μ / L ≤ 0 := by
        have : γ * L ≤ 2 - μ / L := h2; nlinarith
      have := mul_le_mul_of_nonpos_left hPLx (show γ / 2 * (L * γ - 2 + μ / L) ≤ 0 by
        have : 0 ≤ γ / 2 := by positivity
        nlinarith)
      have e : (1 - γ * μ) * (f x - ⨅ y, f y) + γ / 2 * (L * γ - 2 + μ / L) * (2 * μ * (f x - ⨅ y, f y))
          = (1 - γ * μ * (3 - γ * L - μ / L)) * (f x - ⨅ y, f y) := by ring
      linarith
    · push Not at h2
      have hc : 0 ≤ L * γ - 2 + μ / L := by linarith
      have := mul_le_mul_of_nonneg_left hgL (show 0 ≤ γ / 2 * (L * γ - 2 + μ / L) by positivity)
      have e : (1 - γ * μ) * (f x - ⨅ y, f y) + γ / 2 * (L * γ - 2 + μ / L) * (2 * L * (f x - ⨅ y, f y))
          = (1 - γ * L) ^ 2 * (f x - ⨅ y, f y) := by field_simp; ring
      linarith

end CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open CortildKetels2026 in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ γ : ℝ) (hf : LSmooth L f) (hPL : PLIneq μ f)
    (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ) (hγL : γ < 2 / L) (x : E)
    (heta : f (x - min γ (1 / L) • ∇ f x) - (⨅ y, f y)
      ≤ (1 - min γ (1 / L) * μ) * (f x - (⨅ y, f y) - min γ (1 / L) / 2 * ‖∇ f x‖ ^ 2)) :
    f (x - γ • ∇ f x) - (⨅ y, f y) ≤ gdRate L μ γ * (f x - ⨅ y, f y) := by
  apply CortildKetels2026.gd_step_of_with_eta_arch <;> assumption
