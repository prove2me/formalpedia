-- Prove2me | solution 1 for PGDRevision20261113.pgd_mapping_contraction
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T22:21:54.480085+00:00
-- url     : https://prove2.me/submissions/bddd5b67-029c-491b-864e-3858ef0ddf97

import Definitions.hex_c3.hex_b8.Def_PGDRevision20261113_Euclidean
import Mathlib

namespace PMCSol

open PGDMap20261031 PGDRevision20261113 Set
open scoped RealInnerProductSpace

variable {d : ℕ}

theorem line_deriv (f : Space d → ℝ) (g : Space d → Space d)
    (hg : ∀ x, HasGradientAt f (g x) x) (x v : Space d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (inner ℝ (g (x + t • v)) v) t := by
  have h1 := hasGradientAt_iff_hasFDerivAt.1 (hg (x + t • v))
  have h2 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have := h1.comp_hasDerivAt t h2
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using this

theorem first_order (f : Space d → ℝ) (g : Space d → Space d)
    (hg : ∀ x, HasGradientAt f (g x) x) (hc : ConvexOn ℝ univ f) (x y : Space d) :
    f x + inner ℝ (g x) (y - x) ≤ f y := by
  set φ : ℝ → ℝ := fun s => f (x + s • (y - x)) with hφ
  have hconv : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun a _ b _ p q hp hq hpq => ?_⟩
    obtain rfl : q = 1 - p := by linarith
    have e : x + (p • a + (1 - p) • b) • (y - x) =
        p • (x + a • (y - x)) + (1 - p) • (x + b • (y - x)) := by
      simp only [smul_eq_mul]; module
    simp only [hφ, smul_eq_mul] at e ⊢
    rw [show x + (p * a + (1 - p) * b) • (y - x) =
        p • (x + a • (y - x)) + (1 - p) • (x + b • (y - x)) by
      rw [add_smul, mul_smul, mul_smul]; module]
    exact hc.2 trivial trivial hp hq hpq
  have hd := line_deriv f g hg x (y - x) 0
  simp only [zero_smul, add_zero] at hd
  have := hconv.le_slope_of_hasDerivWithinAt (mem_univ 0) (mem_univ 1) one_pos
    hd.hasDerivWithinAt
  rw [slope_def_field] at this
  simp only [hφ, one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, div_one] at this
  linarith

theorem descent (f : Space d → ℝ) (g : Space d → Space d) (L : ℝ)
    (hg : ∀ x, HasGradientAt f (g x) x) (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hL0 : 0 < L) (x y : Space d) :
    f y ≤ f x + inner ℝ (g x) (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  set v := y - x with hv
  set h : ℝ → ℝ := fun s => f (x + s • v) - s * inner ℝ (g x) v - L / 2 * s ^ 2 * ‖v‖ ^ 2 with hh
  have hd : ∀ s, HasDerivAt h (inner ℝ (g (x + s • v)) v - inner ℝ (g x) v - L * s * ‖v‖ ^ 2) s := by
    intro s
    have h1 := line_deriv f g hg x v s
    have h2 := (hasDerivAt_id s).mul_const (inner ℝ (g x) v)
    have h3 := ((hasDerivAt_pow 2 s).const_mul (L / 2)).mul_const (‖v‖ ^ 2)
    have H := (h1.sub h2).sub h3
    have hfun : (((fun s : ℝ => f (x + s • v)) - fun y => id y * inner ℝ (g x) v) -
        fun y => L / 2 * y ^ 2 * ‖v‖ ^ 2) = h := by
      funext u; simp [hh]
    rw [hfun] at H
    exact H.congr_deriv (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
  have hanti : AntitoneOn h (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hd s).deriv]
      have hs0 : 0 ≤ s := hs.1.le
      have c1 : inner ℝ (g (x + s • v)) v - inner ℝ (g x) v = inner ℝ (g (x + s • v) - g x) v := by
        rw [inner_sub_left]
      have c2 := real_inner_le_norm (g (x + s • v) - g x) v
      have c3 := hL (x + s • v) x
      rw [show x + s • v - x = s • v by abel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0] at c3
      have c4 : ‖g (x + s • v) - g x‖ * ‖v‖ ≤ L * (s * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right c3 (norm_nonneg v)
      nlinarith
  have := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [hh, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
  have hxv : x + v = y := by rw [hv]; abel
  rw [hxv] at this
  linarith

theorem strong_lower (f : Space d → ℝ) (g : Space d → Space d) (L : ℝ)
    (hg : ∀ x, HasGradientAt f (g x) x) (hc : ConvexOn ℝ univ f)
    (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) (x y : Space d) :
    f x + inner ℝ (g x) (y - x) + ‖g y - g x‖ ^ 2 / (2 * L) ≤ f y := by
  set w := g y - g x with hw
  set z := y - (1 / L) • w with hz
  have h1 := first_order f g hg hc x z
  have h2 := descent f g L hg hL hL0 y z
  have e1 : z - x = (y - x) - (1 / L) • w := by rw [hz]; abel
  have e2 : z - y = -((1 / L) • w) := by rw [hz]; abel
  rw [e1, inner_sub_right, inner_smul_right] at h1
  rw [e2, inner_neg_right, inner_smul_right, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at h2
  have e3 : inner ℝ (g y) w - inner ℝ (g x) w = ‖w‖ ^ 2 := by
    rw [← inner_sub_left, ← hw, real_inner_self_eq_norm_sq]
  have hL' : L ≠ 0 := hL0.ne'
  have e4 : L / 2 * ((1 / L) ^ 2 * ‖w‖ ^ 2) = ‖w‖ ^ 2 / (2 * L) := by field_simp
  rw [e4] at h2
  have e5 : 1 / L * inner ℝ (g y) w - 1 / L * inner ℝ (g x) w =
      ‖w‖ ^ 2 / (2 * L) + ‖w‖ ^ 2 / (2 * L) := by
    rw [← mul_sub, e3]; field_simp; ring
  linarith

theorem cocoercive (f : Space d → ℝ) (g : Space d → Space d) (L : ℝ)
    (hg : ∀ x, HasGradientAt f (g x) x) (hc : ConvexOn ℝ univ f)
    (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) (x y : Space d) :
    ‖g x - g y‖ ^ 2 / L ≤ inner ℝ (g x - g y) (x - y) := by
  have h1 := strong_lower f g L hg hc hL hL0 x y
  have h2 := strong_lower f g L hg hc hL hL0 y x
  rw [norm_sub_rev] at h1
  have e : inner ℝ (g x - g y) (x - y) = -(inner ℝ (g x) (y - x) + inner ℝ (g y) (x - y)) := by
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [e]
  have : ‖g x - g y‖ ^ 2 / L = ‖g x - g y‖ ^ 2 / (2 * L) + ‖g x - g y‖ ^ 2 / (2 * L) := by
    field_simp; ring
  linarith

theorem grad_step (f : Space d → ℝ) (g : Space d → Space d) (L γ : ℝ)
    (hg : ∀ x, HasGradientAt f (g x) x) (hc : ConvexOn ℝ univ f)
    (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) (hγ : 0 < γ) (hγL : γ * L < 2)
    (x y : Space d) : ‖(x - γ • g x) - (y - γ • g y)‖ ≤ ‖x - y‖ := by
  have hco := cocoercive f g L hg hc hL hL0 x y
  have e : (x - γ • g x) - (y - γ • g y) = (x - y) - γ • (g x - g y) := by
    rw [smul_sub]; abel
  rw [e]
  have hsq : ‖(x - y) - γ • (g x - g y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm]
    set W := ‖g x - g y‖ ^ 2
    have hW : 0 ≤ W := by positivity
    have : W / L * L = W := by field_simp
    have h1 : γ * L * (W / L) ≤ 2 * (W / L) := by
      apply mul_le_mul_of_nonneg_right hγL.le (by positivity)
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

theorem prox_ineq (r : Penalty d) (μ γ : ℝ) (hr : IsPenalty r) (hμ : StrongPenalty r μ)
    (hμ0 : 0 ≤ μ) (hγ : 0 < γ) (a p : Space d) (hp : ProximalPoint r γ a p) (y : Space d) (hy : y ∈ r.domain) :
    r.value p + inner ℝ (a - p) (y - p) / γ + μ / 2 * ‖y - p‖ ^ 2 ≤ r.value y := by
  obtain ⟨hpd, hmin⟩ := hp
  have hcd : Convex ℝ r.domain := hr.2.2.1
  set D := ‖y - p‖ ^ 2
  set I := inner ℝ (p - a) (y - p)
  have hD : 0 ≤ D := by positivity
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
      r.value p + inner ℝ (a - p) (y - p) / γ + μ / 2 * D - r.value y ≤
        t * (μ / 2 * D + D / (2 * γ)) := by
    intro t ht0 ht1
    have hz : t • y + (1 - t) • p ∈ r.domain := hcd hy hpd ht0.le (by linarith) (by ring)
    have h1 := hmin _ hz
    have h2 := hμ y hy p hpd t ⟨ht0.le, ht1⟩
    have e : t • y + (1 - t) • p - a = (p - a) + t • (y - p) := by module
    rw [e, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_sub_rev p a] at h1
    have e2 : inner ℝ (a - p) (y - p) = -I := by
      rw [← inner_neg_left, neg_sub]
    rw [e2]
    have hγ2 : 0 < 2 * γ := by linarith
    have h3 : r.value p ≤ t * r.value y + (1 - t) * r.value p - μ / 2 * t * (1 - t) * D +
        (2 * t * I + t ^ 2 * D) / (2 * γ) := by
      have : (‖a - p‖ ^ 2 + 2 * (t * I) + t ^ 2 * D) / (2 * γ) =
          ‖a - p‖ ^ 2 / (2 * γ) + (2 * t * I + t ^ 2 * D) / (2 * γ) := by
        field_simp; ring
      rw [this] at h1
      linarith
    have h4 : t * (r.value p - I / γ + μ / 2 * D - r.value y) ≤ t * (t * (μ / 2 * D + D / (2 * γ))) := by
      have : (2 * t * I + t ^ 2 * D) / (2 * γ) = t * (I / γ) + t * (t * (D / (2 * γ))) := by
        field_simp
        try ring
      rw [this] at h3
      nlinarith
    have := le_of_mul_le_mul_left h4 ht0
    rw [neg_div]
    linarith
  by_contra hcon
  push Not at hcon
  set δ := r.value p + inner ℝ (a - p) (y - p) / γ + μ / 2 * D - r.value y
  have hδ : 0 < δ := by simp only [δ]; linarith
  set K := μ / 2 * D + D / (2 * γ)
  have hK : 0 ≤ K := by positivity
  set t := min 1 (δ / (2 * (K + 1))) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have h := key t ht0 ht1
  have : t * K < δ := by
    have h1 : t ≤ δ / (2 * (K + 1)) := min_le_right _ _
    calc t * K ≤ δ / (2 * (K + 1)) * K := mul_le_mul_of_nonneg_right h1 hK
      _ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  linarith

end PMCSol

open PGDMap20261031 PGDRevision20261113 in
theorem solution : MappingContractionClaim := by
  intro d r f grad T L mu gamma hr hmu0 hmu hL0 hsm hγ hγL hT
  obtain ⟨hconv, hgrad, hlip⟩ := hsm
  have hcon : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖ / (1 + gamma * mu) := by
    intro x y
    have hp := hT x
    have hq := hT y
    have h1 := PMCSol.prox_ineq r mu gamma hr hmu hmu0 hγ _ (T x) hp (T y) hq.1
    have h2 := PMCSol.prox_ineq r mu gamma hr hmu hmu0 hγ _ (T y) hq (T x) hp.1
    have hab := PMCSol.grad_step f grad L gamma hgrad hconv hlip hL0 hγ hγL x y
    set a := x - gamma • grad x
    set b := y - gamma • grad y
    rw [norm_sub_rev (T y) (T x)] at h1
    have e : inner ℝ (a - T x) (T y - T x) + inner ℝ (b - T y) (T x - T y) =
        ‖T x - T y‖ ^ 2 - inner ℝ (a - b) (T x - T y) := by
      rw [show T y - T x = -(T x - T y) by abel, inner_neg_right, neg_add_eq_sub,
        ← inner_sub_left, show b - T y - (a - T x) = (T x - T y) - (a - b) by abel,
        inner_sub_left, real_inner_self_eq_norm_sq]
    have hsum : inner ℝ (a - T x) (T y - T x) / gamma + inner ℝ (b - T y) (T x - T y) / gamma +
        mu * ‖T x - T y‖ ^ 2 ≤ 0 := by linarith
    rw [← add_div, e] at hsum
    have hk : (1 + gamma * mu) * ‖T x - T y‖ ^ 2 ≤ inner ℝ (a - b) (T x - T y) := by
      have := mul_le_mul_of_nonneg_left hsum hγ.le
      rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_zero] at this
      nlinarith
    have hcs := real_inner_le_norm (a - b) (T x - T y)
    have h3 : ‖a - b‖ * ‖T x - T y‖ ≤ ‖x - y‖ * ‖T x - T y‖ :=
      mul_le_mul_of_nonneg_right hab (norm_nonneg _)
    have hpos : 0 < 1 + gamma * mu := by positivity
    rw [le_div_iff₀ hpos]
    rcases eq_or_lt_of_le (norm_nonneg (T x - T y)) with h0 | h0
    · rw [← h0, zero_mul]; exact norm_nonneg _
    · apply le_of_mul_le_mul_right _ h0
      nlinarith
  refine ⟨hcon, ?_⟩
  intro N x hN hx
  have hstep : ∀ i, i + 1 < N → ‖x (i + 1) - x (i + 2)‖ ≤ ‖x i - x (i + 1)‖ / (1 + gamma * mu) := by
    intro i hi
    show ‖x (i + 1) - x (i + 1 + 1)‖ ≤ _
    rw [hx (i + 1) (by omega), hx i (by omega)]
    exact hcon (x i) (T (x i))
  have hmono : ∀ i, i + 1 < N → ‖x (i + 1) - x (i + 2)‖ ≤ ‖x i - x (i + 1)‖ := fun i hi =>
    (hstep i hi).trans (div_le_self (norm_nonneg _) (by nlinarith))
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := hstep i (by omega)
    rw [div_div, mul_comm gamma, ← div_div]
    exact div_le_div_of_nonneg_right this hγ.le
  · apply div_le_div_of_nonneg_right _ hγ.le
    have key : ∀ k, ∀ i, i + k = N - 1 → ‖x (N - 1) - x N‖ ≤ ‖x i - x (i + 1)‖ := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have : i = N - 1 := by omega
        subst this
        rw [Nat.sub_add_cancel hN]
      | succ k ih =>
        intro i hi
        exact (ih (i + 1) (by omega)).trans (hmono i (by omega))
    exact key (N - 1 - i) i (by omega)
