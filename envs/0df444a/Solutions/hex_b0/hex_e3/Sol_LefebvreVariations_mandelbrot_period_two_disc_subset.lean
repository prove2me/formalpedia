-- Prove2me | solution 1 for LefebvreVariations.mandelbrot_period_two_disc_subset
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T03:34:59.994889+00:00
-- url     : https://prove2.me/submissions/cf331aba-bc4a-40f5-99bd-1657fe6a040a

import Mathlib
import Definitions.hex_8f.hex_17.Def_mandelbrot_sets

set_option autoImplicit false

open Topology Set Function Filter Bornology Metric

theorem solution : Metric.closedBall (-1 : ℂ) (1 / 4) ⊆ Mandelbrot.mandelbrotSet := by
  -- inside the open disc the critical orbit stays in `‖z‖ ≤ 2`; the boundary follows by closure
  have hbd : ∀ c : ℂ, c ∈ ball (-1 : ℂ) (1 / 4) → ∀ k, ‖(fun z : ℂ => z ^ 2 + c)^[k] 0‖ ≤ 2 := by
    intro c hc
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hc
    set f : ℂ → ℂ := fun z => z ^ 2 + c with hf
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = 1 - 4 * (c + 1) := IsAlgClosed.exists_pow_nat_eq _ two_pos
    -- the attracting 2-cycle `p ↦ q ↦ p`
    set p : ℂ := (-1 + s) / 2 with hp
    set q : ℂ := (-1 - s) / 2 with hq
    have hfp : f p = q := by simp only [hf, hp, hq]; linear_combination (1 / 4 : ℂ) * hs
    have hfq : f q = p := by simp only [hf, hp, hq]; linear_combination (1 / 4 : ℂ) * hs
    have hpq : p * q = c + 1 := by simp only [hp, hq]; linear_combination (-1 / 4 : ℂ) * hs
    have hs2 : ‖s‖ < 3 / 2 := by
      have : ‖s‖ ^ 2 ≤ 1 + 4 * ‖c + 1‖ := by
        rw [← norm_pow, hs]
        calc ‖1 - 4 * (c + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖4 * (c + 1)‖ := norm_sub_le _ _
          _ = 1 + 4 * ‖c + 1‖ := by simp
      nlinarith [norm_nonneg s]
    have hP : ‖p‖ < 5 / 4 := by
      have h := norm_add_le (-1 : ℂ) s
      rw [norm_neg, norm_one] at h
      rw [hp, norm_div]; norm_num; linarith
    have hcn : ‖c‖ < 5 / 4 := by
      calc ‖c‖ = ‖(c + 1) + (-1)‖ := by ring_nf
        _ ≤ ‖c + 1‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
        _ < 5 / 4 := by simp; linarith
    -- a small disc `ball p r` that `f ∘ f` maps into itself
    obtain ⟨r, hr0, hr2, trap⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
        ∀ z ∈ ball p r, f (f z) ∈ ball p r := by
      have h0 : (2 * ‖p‖ + 0) * (2 * ‖q‖ + 0 * (2 * ‖p‖ + 0)) < 1 := by
        have : ‖p‖ * ‖q‖ = ‖c + 1‖ := by rw [← norm_mul, hpq]
        nlinarith
      have hev : ∀ᶠ ρ in 𝓝 (0 : ℝ), (2 * ‖p‖ + ρ) * (2 * ‖q‖ + ρ * (2 * ‖p‖ + ρ)) < 1 :=
        (Continuous.tendsto (by fun_prop) 0).eventually (gt_mem_nhds h0)
      obtain ⟨ε, hε, hε1⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_right _ _, fun z hz => ?_⟩
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have hρ := hε1 (y := ‖z - p‖) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        exact hz.trans_le (min_le_left _ _))
      have h1 : p ^ 2 + c = q := hfp
      have h2 : q ^ 2 + c = p := hfq
      have e : f (f z) - p = (z - p) * ((z + p) * (f z + q)) := by
        simp only [hf]; linear_combination h2 + (z ^ 2 + c + q) * h1
      have ha : ‖z + p‖ ≤ ‖z - p‖ + 2 * ‖p‖ := by
        calc ‖z + p‖ = ‖(z - p) + (p + p)‖ := by ring_nf
          _ ≤ ‖z - p‖ + ‖p + p‖ := norm_add_le _ _
          _ ≤ _ := by linarith [norm_add_le p p]
      have hb : ‖f z + q‖ ≤ ‖z - p‖ * (‖z - p‖ + 2 * ‖p‖) + 2 * ‖q‖ := by
        calc ‖f z + q‖ = ‖(z - p) * (z + p) + (q + q)‖ := by
              congr 1; simp only [hf]; linear_combination h1
          _ ≤ ‖z - p‖ * ‖z + p‖ + ‖q + q‖ := by
            simpa [norm_mul] using norm_add_le ((z - p) * (z + p)) (q + q)
          _ ≤ _ := by
            gcongr
            linarith [norm_add_le q q]
      rw [e, norm_mul, norm_mul]
      calc ‖z - p‖ * (‖z + p‖ * ‖f z + q‖)
          ≤ ‖z - p‖ * ((‖z - p‖ + 2 * ‖p‖) * (‖z - p‖ * (‖z - p‖ + 2 * ‖p‖) + 2 * ‖q‖)) := by
            gcongr
        _ ≤ ‖z - p‖ * 1 := by
            gcongr
            nlinarith [hρ]
        _ < min ε (1 / 2) := by simpa using hz
    -- points whose orbit enters the disc are bounded by `2`
    have esc : ∀ (z : ℂ) (m : ℕ), f^[m] z ∈ ball p r → ‖z‖ ≤ 2 := by
      intro z m hz
      by_contra h
      push Not at h
      have step : ∀ w : ℂ, 2 < ‖w‖ → 2 < ‖f w‖ := by
        intro w hw
        have := norm_sub_norm_le (w ^ 2) (-c)
        rw [norm_pow, norm_neg, sub_neg_eq_add] at this
        simp only [hf]; nlinarith
      have : ∀ k, 2 < ‖f^[k] z‖ := by
        intro k; induction k with
        | zero => simpa using h
        | succ k ih => rw [iterate_succ_apply']; exact step _ ih
      have h1 := this m
      rw [mem_ball, dist_eq_norm] at hz
      linarith [norm_sub_norm_le (f^[m] z) p]
    have main : ∃ n, f^[n] 0 ∈ ball p r := by
      by_contra H
      push Not at H
      have hsc : IsSimplyConnected (ball (0 : ℂ) r) := by
        have : ContractibleSpace (ball (0 : ℂ) r) :=
          (convex_ball (0 : ℂ) r).contractibleSpace ⟨0, mem_ball_self hr0⟩
        exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) r))
      -- lift one step backwards along the branch of `√(ψ - c)` through `v`
      have step : ∀ (m : ℕ) (ψ : ℂ → ℂ) (v d : ℂ), DifferentiableOn ℂ ψ (ball 0 r) →
          ψ 0 = v ^ 2 + c → HasDerivAt ψ d 0 → (∀ x ∈ ball (0 : ℂ) r, f^[m] (ψ x) = p + x) →
          ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (ball 0 r) ∧ T 0 = v ∧ v ≠ 0 ∧
            HasDerivAt T (d / (2 * v)) 0 ∧ ∀ x ∈ ball (0 : ℂ) r, f^[m + 1] (T x) = p + x := by
        intro m ψ v d hd h0 hder hit
        have hne : 0 ∉ (fun x => ψ x - c) '' ball (0 : ℂ) r := by
          rintro ⟨x, hx, hx0⟩
          have : ψ x = c := sub_eq_zero.mp hx0
          refine H (m + 1) ?_
          rw [iterate_succ_apply, show f 0 = c by simp [hf], ← this, hit x hx]
          simpa using hx
        obtain ⟨S, hSc, hS⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball
          (g := fun x => ψ x - c) (hd.continuousOn.sub continuousOn_const) hne two_ne_zero
        have hS0 : S 0 ^ 2 = v ^ 2 := by rw [hS 0, h0]; ring
        obtain ⟨T, hTc, hT, hT0⟩ : ∃ T : ℂ → ℂ, ContinuousOn T (ball 0 r) ∧
            (∀ x, T x ^ 2 = ψ x - c) ∧ T 0 = v := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hS0 with h | h
          · exact ⟨S, hSc, hS, h⟩
          · exact ⟨fun x => - S x, hSc.neg, fun x => by simpa using hS x, by simp [h]⟩
        have hTy : ∀ y ∈ ball (0 : ℂ) r, T y ≠ 0 := by
          intro y hy h0'
          have := hT y
          rw [h0', zero_pow two_ne_zero] at this
          exact hne ⟨y, hy, by simpa [eq_comm] using this⟩
        have hTd : ∀ y ∈ ball (0 : ℂ) r, HasDerivAt T (deriv ψ y / (2 * T y)) y := by
          intro y hy
          have hyn : ball (0 : ℂ) r ∈ 𝓝 y := isOpen_ball.mem_nhds hy
          have hψ : HasDerivAt ψ (deriv ψ y) y := (hd.differentiableAt hyn).hasDerivAt
          have hTcy : ContinuousAt T y := hTc.continuousAt hyn
          rw [hasDerivAt_iff_tendsto_slope]
          have h1 : Tendsto (fun x => T x + T y) (𝓝[≠] y) (𝓝 (2 * T y)) := by
            have := (hTcy.tendsto.add_const (T y)).mono_left (nhdsWithin_le_nhds (s := {y}ᶜ))
            rwa [← two_mul] at this
          have h2 := (hasDerivAt_iff_tendsto_slope.mp hψ).div h1
            (mul_ne_zero two_ne_zero (hTy y hy))
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin,
            h1.eventually_ne (mul_ne_zero two_ne_zero (hTy y hy))] with x hx hx2
          have hxy : x - y ≠ 0 := sub_ne_zero.mpr hx
          simp only [slope_def_field, Pi.div_apply]
          field_simp
          linear_combination (-1 : ℂ) * (hT x - hT y)
        refine ⟨T, fun y hy => (hTd y hy).differentiableAt.differentiableWithinAt,
          hT0, hT0 ▸ hTy 0 (mem_ball_self hr0), ?_, fun x hx => ?_⟩
        · have := hTd 0 (mem_ball_self hr0)
          rwa [hT0, hder.deriv] at this
        · rw [iterate_succ_apply, show f (T x) = ψ x by simp [hf, hT x], hit x hx]
      have hp0 : p ≠ 0 := by
        rintro h
        exact H 0 (by simpa [h] using hr0)
      have hq0 : q ≠ 0 := by
        intro h
        have hc1 : c = -1 := by
          have := hpq
          rw [h, mul_zero] at this
          linear_combination (-1 : ℂ) * this
        have hp1 : p = -1 := by
          have : p + q = -1 := by simp only [hp, hq]; ring
          simpa [h] using this
        exact H 1 (by simpa [hf, hc1, hp1] using hr0)
      have lift : ∀ j : ℕ, ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 r) ∧ ψ 0 = p ∧
          HasDerivAt ψ (((4 * (c + 1)) ^ j)⁻¹) 0 ∧
          ∀ x ∈ ball (0 : ℂ) r, f^[2 * j] (ψ x) = p + x := by
        intro j
        induction j with
        | zero =>
          exact ⟨fun x => p + x, by fun_prop, by simp,
            by simpa using (hasDerivAt_id (0 : ℂ)).const_add p, by simp⟩
        | succ j ih =>
          obtain ⟨ψ, hd, h0, hder, hit⟩ := ih
          obtain ⟨T, hTd, hT0, -, hTder, hTit⟩ :=
            step _ ψ q _ hd (by rw [h0]; exact (show q ^ 2 + c = p from hfq).symm) hder hit
          obtain ⟨U, hUd, hU0, -, hUder, hUit⟩ :=
            step _ T p _ hTd (by rw [hT0]; exact (show p ^ 2 + c = q from hfp).symm) hTder hTit
          refine ⟨U, hUd, hU0, ?_, fun x hx => ?_⟩
          · convert hUder using 1
            rw [← hpq, show (4 * (p * q)) ^ (j + 1) = (4 * (p * q)) ^ j * (2 * q * (2 * p)) by ring,
              mul_inv, div_div, div_eq_mul_inv]
          · rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]; exact hUit x hx
      have h4 : ‖4 * (c + 1)‖ < 1 := by
        rw [norm_mul]; simp; linarith
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hr0 (by norm_num : (0 : ℝ) < 4)) h4
      obtain ⟨ψ, hd, h0, hder, hit⟩ := lift j
      have hmaps : MapsTo ψ (ball 0 r) (closedBall (ψ 0) 4) := by
        intro x hx
        have h2 := esc _ (2 * j) (by rw [hit x hx]; simpa using hx)
        rw [mem_closedBall, dist_eq_norm, h0]
        linarith [norm_sub_le (ψ x) p]
      have := Complex.norm_deriv_le_div_of_mapsTo_ball hd hmaps hr0
      have h3 : 0 < ‖4 * (c + 1)‖ ^ j := by
        refine pow_pos (norm_pos_iff.mpr ?_) j
        rw [← hpq]; exact mul_ne_zero (by norm_num) (mul_ne_zero hp0 hq0)
      rw [hder.deriv, norm_inv, norm_pow, inv_eq_one_div, div_le_div_iff₀ h3 hr0] at this
      linarith
    obtain ⟨n, hn⟩ := main
    have hin : ∀ j, f^[n + 2 * j] 0 ∈ ball p r := by
      intro j
      induction j with
      | zero => simpa using hn
      | succ j ih =>
        rw [show n + 2 * (j + 1) = n + 2 * j + 1 + 1 by ring, iterate_succ_apply',
          iterate_succ_apply']
        exact trap _ ih
    intro k
    exact esc _ (n + k) (by
      rw [← iterate_add_apply, show n + k + k = n + 2 * k by ring]; exact hin k)
  have hcont : ∀ k : ℕ, Continuous fun c : ℂ => (fun z : ℂ => z ^ 2 + c)^[k] 0 := by
    intro k
    induction k with
    | zero => simp [continuous_const]
    | succ k ih => simp only [iterate_succ_apply']; fun_prop
  intro c hc
  have hall : ∀ k, ‖(fun z : ℂ => z ^ 2 + c)^[k] 0‖ ≤ 2 := fun k =>
    closure_minimal (s := ball (-1 : ℂ) (1 / 4)) (fun c' hc' => hbd c' hc' k)
      (isClosed_le (continuous_norm.comp (hcont k)) continuous_const)
      (by rw [closure_ball _ (by norm_num)]; exact hc)
  intro ht
  obtain ⟨k, hk⟩ :=
    (ht.eventually (isBounded_def.mp (isBounded_closedBall (x := (0 : ℂ)) (r := 2)))).exists
  simp only [mem_closedBall, dist_zero_right] at hk
  exact hk (hall k)

