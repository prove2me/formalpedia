-- Prove2me | solution 1 for LefebvreVariations.mandelbrot_cardioid_subset
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T03:34:58.790323+00:00
-- url     : https://prove2.me/submissions/fd7aa689-0f54-4935-bc77-863b43de1a89

import Mathlib
import Definitions.hex_8f.hex_17.Def_mandelbrot_sets

set_option autoImplicit false

open Topology Set Function Filter Bornology Metric

theorem solution :
    {c : ℂ | ∃ μ : ℂ, ‖μ‖ < 1 ∧ c = μ / 2 - μ ^ 2 / 4} ⊆ Mandelbrot.mandelbrotSet := by
  rintro c ⟨μ, hμ, rfl⟩
  set c : ℂ := μ / 2 - μ ^ 2 / 4 with hc
  set f : ℂ → ℂ := fun z => z ^ 2 + c with hf
  set r : ℝ := 1 - ‖μ‖ with hr
  have hr0 : 0 < r := by linarith
  have hpn : ‖μ / 2‖ = ‖μ‖ / 2 := by simp
  -- the disc of radius `r` around the attracting fixed point `μ / 2` is invariant
  have trap : ∀ z ∈ ball (μ / 2) r, f z ∈ ball (μ / 2) r := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have : f z - μ / 2 = (z - μ / 2) * (z + μ / 2) := by simp only [hf, hc]; ring
    have h2 : ‖z + μ / 2‖ ≤ 1 := by
      calc ‖z + μ / 2‖ = ‖(z - μ / 2) + μ‖ := by ring_nf
        _ ≤ ‖z - μ / 2‖ + ‖μ‖ := norm_add_le _ _
        _ ≤ 1 := by linarith
    rw [this, norm_mul]
    nlinarith [norm_nonneg (z - μ / 2)]
  -- points whose orbit enters the disc are bounded by `2`
  have esc : ∀ (z : ℂ) (m : ℕ), f^[m] z ∈ ball (μ / 2) r → ‖z‖ ≤ 2 := by
    intro z m hz
    by_contra h
    push Not at h
    have hcn : ‖c‖ ≤ 3 / 4 := by
      calc ‖c‖ ≤ ‖μ / 2‖ + ‖μ ^ 2 / 4‖ := norm_sub_le _ _
        _ ≤ 3 / 4 := by
          rw [hpn, norm_div, norm_pow]
          have : ‖(4 : ℂ)‖ = 4 := by simp
          rw [this]; nlinarith [norm_nonneg μ]
    have step : ∀ w : ℂ, 2 < ‖w‖ → 2 < ‖f w‖ := by
      intro w hw
      have : ‖w ^ 2‖ - ‖c‖ ≤ ‖w ^ 2 + c‖ := by
        have := norm_sub_norm_le (w ^ 2) (-c)
        simpa [sub_eq_add_neg] using this
      rw [norm_pow] at this
      simp only [hf]; nlinarith
    have : ∀ k, 2 < ‖f^[k] z‖ := by
      intro k; induction k with
      | zero => simpa using h
      | succ k ih => rw [iterate_succ_apply']; exact step _ ih
    have h1 := this m
    rw [mem_ball, dist_eq_norm] at hz
    have := norm_sub_norm_le (f^[m] z) (μ / 2)
    rw [hpn] at this
    nlinarith [norm_nonneg μ]
  -- otherwise lift the disc backwards along inverse branches with multiplier `μ⁻ⁿ`
  have main : ∃ n, f^[n] 0 ∈ ball (μ / 2) r := by
    by_contra H
    push Not at H
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact H 0 (by simp [hr])
    have hsc : IsSimplyConnected (ball (0 : ℂ) r) := by
      have : ContractibleSpace (ball (0 : ℂ) r) :=
        (convex_ball (0 : ℂ) r).contractibleSpace ⟨0, mem_ball_self hr0⟩
      exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) r))
    have lift : ∀ k : ℕ, ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 r) ∧ ψ 0 = μ / 2 ∧
        HasDerivAt ψ ((μ ^ k)⁻¹) 0 ∧ ∀ x ∈ ball (0 : ℂ) r, f^[k] (ψ x) = μ / 2 + x := by
      intro k
      induction k with
      | zero =>
        exact ⟨fun x => μ / 2 + x, by fun_prop, by simp,
          by simpa using (hasDerivAt_id (0 : ℂ)).const_add (μ / 2), by simp⟩
      | succ k ih =>
        obtain ⟨ψ, hd, h0, hder, hit⟩ := ih
        have hne : 0 ∉ (fun x => ψ x - c) '' ball (0 : ℂ) r := by
          rintro ⟨x, hx, hx0⟩
          have : ψ x = c := sub_eq_zero.mp hx0
          refine H (k + 1) ?_
          rw [iterate_succ_apply, show f 0 = c by simp [hf], ← this, hit x hx]
          simpa using hx
        obtain ⟨S, hSc, hS⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball
          (g := fun x => ψ x - c) (hd.continuousOn.sub continuousOn_const) hne two_ne_zero
        have hS0 : S 0 ^ 2 = (μ / 2) ^ 2 := by
          rw [hS 0, h0]; simp only [hc]; ring
        obtain ⟨T, hTc, hT, hT0⟩ : ∃ T : ℂ → ℂ, ContinuousOn T (ball 0 r) ∧
            (∀ x, T x ^ 2 = ψ x - c) ∧ T 0 = μ / 2 := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hS0 with h | h
          · exact ⟨S, hSc, hS, h⟩
          · refine ⟨fun x => - S x, hSc.neg, fun x => by simpa using hS x, by simp [h]⟩
        have hTd : ∀ y ∈ ball (0 : ℂ) r, HasDerivAt T (deriv ψ y / (2 * T y)) y := by
          intro y hy
          have hyn : ball (0 : ℂ) r ∈ 𝓝 y := isOpen_ball.mem_nhds hy
          have hψ : HasDerivAt ψ (deriv ψ y) y := (hd.differentiableAt hyn).hasDerivAt
          have hTy : T y ≠ 0 := by
            intro h0'
            have := hT y
            rw [h0', zero_pow two_ne_zero] at this
            exact hne ⟨y, hy, by simpa [eq_comm] using this⟩
          have hTcy : ContinuousAt T y := hTc.continuousAt hyn
          rw [hasDerivAt_iff_tendsto_slope]
          have h1 : Tendsto (fun x => T x + T y) (𝓝[≠] y) (𝓝 (2 * T y)) := by
            have := (hTcy.tendsto.add_const (T y)).mono_left (nhdsWithin_le_nhds (s := {y}ᶜ))
            rwa [← two_mul] at this
          have h2 := (hasDerivAt_iff_tendsto_slope.mp hψ).div h1 (mul_ne_zero two_ne_zero hTy)
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin,
            h1.eventually_ne (mul_ne_zero two_ne_zero hTy)] with x hx hx2
          have hxy : x - y ≠ 0 := sub_ne_zero.mpr hx
          simp only [slope_def_field, Pi.div_apply]
          field_simp
          linear_combination (-1 : ℂ) * (hT x - hT y)
        refine ⟨T, fun y hy => (hTd y hy).differentiableAt.differentiableWithinAt, hT0,
          ?_, fun x hx => ?_⟩
        · have := hTd 0 (mem_ball_self hr0)
          rw [hT0, hder.deriv] at this
          convert this using 1
          field_simp
          ring
        · rw [iterate_succ_apply, show f (T x) = ψ x by simp [hf, hT x], hit x hx]
    -- Schwarz lemma bounds the multipliers
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hr0 (by norm_num : (0 : ℝ) < 3)) hμ
    obtain ⟨ψ, hd, h0, hder, hit⟩ := lift k
    have hmaps : MapsTo ψ (ball 0 r) (closedBall (ψ 0) 3) := by
      intro x hx
      have h2 := esc _ k (by rw [hit x hx]; simpa using hx)
      rw [mem_closedBall, dist_eq_norm, h0]
      have := norm_sub_le (ψ x) (μ / 2)
      rw [hpn] at this
      linarith
    have := Complex.norm_deriv_le_div_of_mapsTo_ball hd hmaps hr0
    have h3 : 0 < ‖μ‖ ^ k := pow_pos (norm_pos_iff.mpr hμ0) k
    rw [hder.deriv, norm_inv, norm_pow, inv_eq_one_div, div_le_div_iff₀ h3 hr0] at this
    linarith
  obtain ⟨n, hn⟩ := main
  have hin : ∀ j, f^[j] (f^[n] 0) ∈ ball (μ / 2) r := by
    intro j
    induction j with
    | zero => simpa using hn
    | succ j ih => rw [iterate_succ_apply']; exact trap _ ih
  have hb : ∀ k, ‖f^[k] 0‖ ≤ 2 := fun k =>
    esc _ n (by rw [← iterate_add_apply, add_comm, iterate_add_apply]; exact hin k)
  intro ht
  obtain ⟨k, hk⟩ :=
    (ht.eventually (isBounded_def.mp (isBounded_closedBall (x := (0 : ℂ)) (r := 2)))).exists
  simp only [mem_closedBall, dist_zero_right] at hk
  exact hk (hb k)

