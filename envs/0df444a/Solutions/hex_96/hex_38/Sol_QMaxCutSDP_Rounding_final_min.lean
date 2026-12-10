-- Prove2me | solution 1 for QMaxCutSDP.Rounding.final_min
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T03:28:36.061395+00:00
-- url     : https://prove2.me/submissions/66bfd0a8-64ec-4146-8341-8991d0adb6af

import Mathlib
import Definitions.hex_8c.hex_0f.Def_QMaxCutSDP_Rounding_Model

open Matrix MeasureTheory

namespace QMaxCutSDPPortFinalMin

open QMaxCutSDP.Rounding

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x)
    (hf' : ∀ x ≥ 0, 0 ≤ f' x)
    (hf0 : 0 ≤ f 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hf y (interior_subset hy)).deriv]; exact hf' y (interior_subset hy))
  exact hf0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma sin_le_id {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have := nonneg_of_deriv_nonneg (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
    (fun t _ => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [Real.cos_le_one t]) (by simp) hx
  linarith

private lemma cos_ge_2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have := nonneg_of_deriv_nonneg (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t)
    (fun t _ => ((Real.hasDerivAt_cos t).sub
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
      (by norm_num; ring))
    (fun t ht => by linarith [sin_le_id ht]) (by norm_num) hx
  linarith

private lemma sin_ge_3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have := nonneg_of_deriv_nonneg (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (fun t _ => ((Real.hasDerivAt_sin t).sub
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv
      (by norm_num; ring))
    (fun t ht => by linarith [cos_ge_2 ht]) (by norm_num) hx
  linarith

private lemma cos_le_4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := nonneg_of_deriv_nonneg (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (fun t _ => ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv
      (by norm_num; ring))
    (fun t ht => by linarith [sin_ge_3 ht]) (by norm_num) hx
  linarith

private lemma sin_le_5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := nonneg_of_deriv_nonneg (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (fun t _ => ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv
      (by norm_num; ring))
    (fun t ht => by linarith [cos_le_4 ht]) (by norm_num) hx
  linarith

private lemma cos_ge_6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have := nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (fun t _ => ((Real.hasDerivAt_cos t).sub
      ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv
      (by norm_num; ring))
    (fun t ht => by linarith [sin_le_5 ht]) (by norm_num) hx
  linarith

private lemma sin_ge_7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have := nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t _ => ((Real.hasDerivAt_sin t).sub
      ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv
      (by norm_num; ring))
    (fun t ht => by linarith [cos_ge_6 ht]) (by norm_num) hx
  linarith

private lemma cos_le_8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have := nonneg_of_deriv_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (fun t _ => ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
      ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t)).congr_deriv
      (by norm_num; ring))
    (fun t ht => by linarith [sin_ge_7 ht]) (by norm_num) hx
  linarith

private lemma sin_le_9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have := nonneg_of_deriv_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (fun t _ => ((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
      ((hasDerivAt_pow 9 t).div_const 362880)).sub (Real.hasDerivAt_sin t)).congr_deriv
      (by norm_num; ring))
    (fun t ht => by linarith [cos_le_8 ht]) (by norm_num) hx
  linarith

private lemma sin_antitone_pi_div_two_pi :
    AntitoneOn Real.sin (Set.Icc (Real.pi / 2) Real.pi) :=
  antitoneOn_of_deriv_nonpos (convex_Icc (Real.pi / 2) Real.pi)
    Real.continuous_sin.continuousOn
    Real.differentiable_sin.differentiableOn
    (fun u hu => by
      rw [interior_Icc] at hu
      rw [Real.deriv_sin]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_lt hu.1) (by linarith [hu.2, Real.pi_pos]))

private lemma sin_monotone_zero_pi_div_two :
    MonotoneOn Real.sin (Set.Icc 0 (Real.pi / 2)) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    Real.continuous_sin.continuousOn
    Real.differentiable_sin.differentiableOn
    (fun u hu => by
      rw [interior_Icc] at hu
      rw [Real.deriv_sin]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], le_of_lt hu.2⟩)

private lemma gw_ineq_on_Icc (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    (87856 / 100000 : ℝ) * (Real.pi / 2) * (1 - Real.cos θ) ≤ θ := by
  set c : ℝ := (87856 / 100000 : ℝ) * (Real.pi / 2)
  have hc_lo : (87856 / 100000 : ℝ) * (3.141592 / 2) < c := by
    dsimp [c]; linarith [Real.pi_gt_d6]
  have hc_hi : c < (87856 / 100000 : ℝ) * (3.141593 / 2) := by
    dsimp [c]; linarith [Real.pi_lt_d6]
  have hc_pos : 0 < c := by linarith
  set f : ℝ → ℝ := fun t => t - c * (1 - Real.cos t)
  suffices hf_nn : 0 ≤ f θ by dsimp [f] at hf_nn; linarith
  have hf_deriv : ∀ t, HasDerivAt f (1 - c * Real.sin t) t := fun t =>
    ((hasDerivAt_id t).sub
      (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul c)).congr_deriv
      (by ring)
  rcases le_or_gt θ (Real.pi / 2) with hle | hgt
  · rcases le_or_gt 0 (1 - c * Real.sin θ) with hfp | hfp
    · have hmono : MonotoneOn f (Set.Icc 0 θ) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
          (fun u _ => (hf_deriv u).continuousAt.continuousWithinAt)
          (fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Icc] at hu
            rw [(hf_deriv u).deriv]
            have hsin : Real.sin u ≤ Real.sin θ :=
              sin_monotone_zero_pi_div_two ⟨le_of_lt hu.1, (le_of_lt hu.2).trans hle⟩ ⟨h0, hle⟩ (le_of_lt hu.2)
            nlinarith)
      have h0' := hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
      have hf0 : f 0 = 0 := by dsimp [f]; simp
      linarith
    · have hanti : AntitoneOn f (Set.Icc θ (Real.pi / 2)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc θ (Real.pi / 2))
          (fun u _ => (hf_deriv u).continuousAt.continuousWithinAt)
          (fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Icc] at hu
            rw [(hf_deriv u).deriv]
            have hsin : Real.sin θ ≤ Real.sin u :=
              sin_monotone_zero_pi_div_two ⟨h0, hle⟩ ⟨h0.trans (le_of_lt hu.1), le_of_lt hu.2⟩ (le_of_lt hu.1)
            nlinarith)
      have hpi2' := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      have hfpi2 : 0 ≤ f (Real.pi / 2) := by
        dsimp [f]; rw [Real.cos_pi_div_two]; linarith [Real.pi_gt_d6]
      linarith
  · set t0 : ℝ := 233111 / 100000
    have ht0_lo : Real.pi / 2 ≤ t0 := by dsimp [t0]; linarith [Real.pi_lt_d6]
    have ht0_hi : t0 ≤ Real.pi := by dsimp [t0]; linarith [Real.pi_gt_d6]
    have htan : f t0 + (1 - c * Real.sin t0) * (θ - t0) ≤ f θ := by
      have hg_deriv : ∀ t, HasDerivAt (fun u => f u - (f t0 + (1 - c * Real.sin t0) * (u - t0)))
          ((1 - c * Real.sin t) - (1 - c * Real.sin t0)) t := fun t =>
        ((hf_deriv t).sub
          ((hasDerivAt_const t (f t0)).add
            (((hasDerivAt_id t).sub (hasDerivAt_const t t0)).const_mul (1 - c * Real.sin t0)))).congr_deriv
          (by ring)
      have hfp_mono : MonotoneOn (fun t => 1 - c * Real.sin t) (Set.Icc (Real.pi / 2) Real.pi) := by
        intro a ha b hb hab
        have hsin : Real.sin b ≤ Real.sin a := sin_antitone_pi_div_two_pi ha hb hab
        nlinarith
      rcases le_or_gt t0 θ with hle_t0 | hgt_t0
      · have hmono : MonotoneOn (fun u => f u - (f t0 + (1 - c * Real.sin t0) * (u - t0)))
            (Set.Icc t0 Real.pi) :=
          monotoneOn_of_deriv_nonneg (convex_Icc t0 Real.pi)
            (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
            (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [interior_Icc] at hu
              rw [(hg_deriv u).deriv]
              have hu' : u ∈ Set.Icc (Real.pi / 2) Real.pi :=
                ⟨ht0_lo.trans (le_of_lt hu.1), le_of_lt hu.2⟩
              linarith [hfp_mono ⟨ht0_lo, ht0_hi⟩ hu' (le_of_lt hu.1)])
        have h0' := hmono ⟨le_rfl, ht0_hi⟩ ⟨hle_t0, hπ⟩ hle_t0
        simp only [sub_self, mul_zero, add_zero] at h0'
        linarith
      · have hanti : AntitoneOn (fun u => f u - (f t0 + (1 - c * Real.sin t0) * (u - t0)))
            (Set.Icc (Real.pi / 2) t0) :=
          antitoneOn_of_deriv_nonpos (convex_Icc (Real.pi / 2) t0)
            (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
            (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [interior_Icc] at hu
              rw [(hg_deriv u).deriv]
              have hu' : u ∈ Set.Icc (Real.pi / 2) Real.pi :=
                ⟨le_of_lt hu.1, (le_of_lt hu.2).trans ht0_hi⟩
              linarith [hfp_mono hu' ⟨ht0_lo, ht0_hi⟩ (le_of_lt hu.2)])
        have h0' := hanti ⟨hgt.le, hgt_t0.le⟩ ⟨ht0_lo, le_rfl⟩ hgt_t0.le
        simp only [sub_self, mul_zero, add_zero] at h0'
        linarith
    set v : ℝ := 233111 / 400000
    have hv0 : 0 ≤ v := by dsimp [v]; norm_num
    have hc1_lo : (0.8349369 : ℝ) ≤ Real.cos v := by
      have h := cos_ge_6 hv0; dsimp [v] at h; norm_num at h; linarith
    have hc1_hi : Real.cos v ≤ (0.8349373 : ℝ) := by
      have h := cos_le_8 hv0; dsimp [v] at h; norm_num at h; linarith
    have hs1_lo : (0.5503450 : ℝ) ≤ Real.sin v := by
      have h := sin_ge_7 hv0; dsimp [v] at h; norm_num at h; linarith
    have hs1_hi : Real.sin v ≤ (0.5503451 : ℝ) := by
      have h := sin_le_9 hv0; dsimp [v] at h; norm_num at h; linarith
    have hc2_lo : (0.3942392 : ℝ) ≤ Real.cos (2 * v) := by
      rw [Real.cos_two_mul]; nlinarith only [hc1_lo]
    have hc2_hi : Real.cos (2 * v) ≤ (0.3942407 : ℝ) := by
      rw [Real.cos_two_mul]; nlinarith only [hc1_lo, hc1_hi]
    have hs2_lo : (0.9190066 : ℝ) ≤ Real.sin (2 * v) := by
      rw [Real.sin_two_mul]; nlinarith only [hs1_lo, hc1_lo]
    have hs2_hi : Real.sin (2 * v) ≤ (0.9190075 : ℝ) := by
      rw [Real.sin_two_mul]; nlinarith only [hs1_lo, hs1_hi, hc1_lo, hc1_hi]
    have ht0_eq : t0 = 2 * (2 * v) := by dsimp [t0, v]; norm_num
    have hc4_lo : (-0.6891510 : ℝ) ≤ Real.cos t0 := by
      rw [ht0_eq, Real.cos_two_mul]; nlinarith only [hc2_lo]
    have hs4_lo : (0.7246168 : ℝ) ≤ Real.sin t0 := by
      rw [ht0_eq, Real.sin_two_mul]; nlinarith only [hs2_lo, hc2_lo]
    have hs4_hi : Real.sin t0 ≤ (0.7246204 : ℝ) := by
      rw [ht0_eq, Real.sin_two_mul]; nlinarith only [hs2_lo, hs2_hi, hc2_lo, hc2_hi]
    have hf0_lo : (15 / 1000000 : ℝ) ≤ f t0 := by dsimp [f, t0]; nlinarith only [hc4_lo, hc_hi, hc_pos]
    have hfp_lo : (-1 / 100000 : ℝ) ≤ 1 - c * Real.sin t0 := by nlinarith only [hs4_hi, hc_hi, hc_pos]
    have hfp_hi : 1 - c * Real.sin t0 ≤ (1 / 100000 : ℝ) := by nlinarith only [hs4_lo, hc_lo, hc_pos]
    have hdiff_lo : (-82 / 100 : ℝ) ≤ θ - t0 := by dsimp [t0]; linarith [Real.pi_gt_d6]
    have hdiff_hi : θ - t0 ≤ (82 / 100 : ℝ) := by dsimp [t0]; linarith [Real.pi_lt_d6]
    have hprod_lo : (-82 / 10000000 : ℝ) ≤ (1 - c * Real.sin t0) * (θ - t0) := by
      rcases le_or_gt 0 (1 - c * Real.sin t0) with h | h
      · nlinarith only [h, hfp_hi, hdiff_lo]
      · nlinarith only [h, hfp_lo, hdiff_hi]
    calc (0 : ℝ) ≤ 15 / 1000000 + (-82 / 10000000) := by norm_num
      _ ≤ f t0 + (1 - c * Real.sin t0) * (θ - t0) := add_le_add hf0_lo hprod_lo
      _ ≤ f θ := htan

private lemma alphaGW_ge : (87856 / 100000 : ℝ) ≤ alphaGW := by
  unfold alphaGW
  refine le_csInf ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
  rintro y ⟨t, ⟨ht1, ht2⟩, rfl⟩
  have hden : 0 < 1 / 2 - t / 2 := by linarith
  rw [le_div_iff₀ hden]
  set θ : ℝ := Real.arccos t
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg t
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi t
  have hcos : Real.cos θ = t := Real.cos_arccos ht1 ht2.le
  have hmain := gw_ineq_on_Icc θ hθ0 hθπ
  rw [hcos] at hmain
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [le_div_iff₀ hpi_pos]
  linarith

private lemma exp_neg_le_one_sub_add_half_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have hquad_pos : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  have hexp_lb : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    have h := Real.sum_le_exp_of_nonneg hy 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
      zero_add] at h
    linarith
  have hprod : 1 ≤ (1 - y + y ^ 2 / 2) * Real.exp y := by
    calc (1 : ℝ) ≤ 1 + y ^ 4 / 4 := by linarith [show 0 ≤ y ^ 4 / 4 by positivity]
      _ = (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) := by ring
      _ ≤ (1 - y + y ^ 2 / 2) * Real.exp y := mul_le_mul_of_nonneg_left hexp_lb hquad_pos
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-y)).le
  rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

end QMaxCutSDPPortFinalMin

open QMaxCutSDP.Rounding

theorem solution (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (0.562 : ℝ) ≤ alphaGW / 6 *
      (1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) *
        Real.exp (-alpha0 * (1 - γ)) + Real.exp (-2 * alpha0 * (1 - γ))) *
      ((2 + γ) / (1 + γ)) := by
  rcases hγ with ⟨h0, h1⟩
  have hagw : (87856 / 100000 : ℝ) ≤ alphaGW := QMaxCutSDPPortFinalMin.alphaGW_ge
  set e1 : ℝ := 1 - alpha0 * (1 - γ)
  have he1_pos : 0 < e1 := by dsimp [e1, alpha0]; linarith
  have hexp1 : e1 ≤ Real.exp (-alpha0 * (1 - γ)) := by
    have h := Real.add_one_le_exp (-alpha0 * (1 - γ))
    dsimp [e1]; linarith
  have hexp1_sq : e1 ^ 2 ≤ Real.exp (-2 * alpha0 * (1 - γ)) := by
    have hsq : e1 ^ 2 ≤ (Real.exp (-alpha0 * (1 - γ))) ^ 2 := by nlinarith
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * (-alpha0 * (1 - γ)) = -2 * alpha0 * (1 - γ) by
      push_cast; ring] at hsq
  set u : ℝ := 2 * alpha0 * γ
  have hu0 : 0 ≤ u := by dsimp [u, alpha0]; linarith
  have hexp2 : Real.exp (-2 * alpha0 * γ) ≤ 1 - u + u ^ 2 / 2 := by
    have h := QMaxCutSDPPortFinalMin.exp_neg_le_one_sub_add_half_sq hu0
    simpa [u, neg_mul] using h
  set q : ℝ := u - u ^ 2 / 2
  have hq0 : 0 ≤ q := by dsimp [q, u, alpha0]; nlinarith
  have hq_le : q ≤ 1 - Real.exp (-2 * alpha0 * γ) := by dsimp [q]; linarith
  have hsqrt_le : Real.sqrt q ≤ Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) :=
    Real.sqrt_le_sqrt hq_le
  set C : ℝ := 38381 / 10000
  have hC_bound : (0.562 : ℝ) ≤ (87856 / 100000 / 6 : ℝ) * C := by dsimp [C]; norm_num
  have hmain_poly : C * (1 + γ) ≤ (2 + γ) * (1 + 2 * Real.sqrt q * e1 + e1 ^ 2) := by
    set D : ℝ := C * (1 + γ) - (2 + γ) * (1 + e1 ^ 2)
    set D0 : ℝ := -631 / 500000
    set Q : ℝ := 1761143 / 1000000 - 41 / 500 * γ - 1681 / 1000000 * γ ^ 2
    have hD_eq : D = D0 + γ * Q := by dsimp [D, D0, Q, C, e1, alpha0]; ring
    have hD_le : D ≤ γ * Q := by rw [hD_eq]; dsimp [D0]; linarith
    have hQ_pos : 0 ≤ γ * Q := by
      have hQ0 : 0 ≤ Q := by dsimp [Q]; nlinarith
      exact mul_nonneg h0 hQ0
    have hR_nonneg :
        0 ≤ (2 * (2 + γ) * e1) ^ 2 * (2 * alpha0 - 2 * alpha0 ^ 2 * γ) - γ * Q ^ 2 := by
      have hbern :
          (2 * (2 + γ) * e1) ^ 2 * (2 * alpha0 - 2 * alpha0 ^ 2 * γ) - γ * Q ^ 2 =
            (37706921 / 31250000 : ℝ) * (1 - γ) ^ 5 +
            (4191805741199 / 1000000000000 : ℝ) * γ * (1 - γ) ^ 4 +
            (1335792004287 / 250000000000 : ℝ) * γ ^ 2 * (1 - γ) ^ 3 +
            (4617799427 / 1562500000 : ℝ) * γ ^ 3 * (1 - γ) ^ 2 +
            (76815319467 / 125000000000 : ℝ) * γ ^ 4 * (1 - γ) +
            (4272309639 / 250000000000 : ℝ) * γ ^ 5 := by
        dsimp [e1, alpha0, Q]; ring
      rw [hbern]
      have h1g : 0 ≤ 1 - γ := by linarith
      positivity
    have hsq_ineq : (γ * Q) ^ 2 ≤ (2 * (2 + γ) * e1 * Real.sqrt q) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq0]
      have hq_fac : q = γ * (2 * alpha0 - 2 * alpha0 ^ 2 * γ) := by dsimp [q, u]; ring
      rw [hq_fac]
      have hmul := mul_nonneg h0 hR_nonneg
      linarith
    have hlhs_nn : 0 ≤ 2 * (2 + γ) * e1 * Real.sqrt q := by
      have h2g : 0 ≤ 2 + γ := by linarith
      positivity
    have hlin : γ * Q ≤ 2 * (2 + γ) * e1 * Real.sqrt q := by nlinarith
    dsimp [D] at hD_le
    linarith
  have h1g_pos : 0 < 1 + γ := by linarith
  have hfrac_le :
      C ≤ (1 + 2 * Real.sqrt q * e1 + e1 ^ 2) * ((2 + γ) / (1 + γ)) := by
    rw [mul_div_assoc', le_div_iff₀ h1g_pos]; linarith
  have hbracket_le :
      1 + 2 * Real.sqrt q * e1 + e1 ^ 2 ≤
        1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) * Real.exp (-alpha0 * (1 - γ)) +
          Real.exp (-2 * alpha0 * (1 - γ)) := by
    have hmid :
        Real.sqrt q * e1 ≤
          Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) * Real.exp (-alpha0 * (1 - γ)) :=
      mul_le_mul hsqrt_le hexp1 he1_pos.le (Real.sqrt_nonneg _)
    linarith
  have hfrac_nn : 0 ≤ (2 + γ) / (1 + γ) := by positivity
  have hterm_nn : 0 ≤ (1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) *
      Real.exp (-alpha0 * (1 - γ)) + Real.exp (-2 * alpha0 * (1 - γ))) * ((2 + γ) / (1 + γ)) := by
    have hnn1 : 0 ≤ 1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) *
        Real.exp (-alpha0 * (1 - γ)) + Real.exp (-2 * alpha0 * (1 - γ)) := by
      have := Real.exp_pos (-alpha0 * (1 - γ))
      have := Real.exp_pos (-2 * alpha0 * (1 - γ))
      have := Real.sqrt_nonneg (1 - Real.exp (-2 * alpha0 * γ))
      positivity
    exact mul_nonneg hnn1 hfrac_nn
  calc (0.562 : ℝ)
      ≤ (87856 / 100000 / 6 : ℝ) * C := hC_bound
    _ ≤ (87856 / 100000 / 6 : ℝ) *
          ((1 + 2 * Real.sqrt q * e1 + e1 ^ 2) * ((2 + γ) / (1 + γ))) :=
        mul_le_mul_of_nonneg_left hfrac_le (by norm_num)
    _ ≤ (87856 / 100000 / 6 : ℝ) *
          ((1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) * Real.exp (-alpha0 * (1 - γ)) +
            Real.exp (-2 * alpha0 * (1 - γ))) * ((2 + γ) / (1 + γ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbracket_le hfrac_nn) (by norm_num)
    _ ≤ (alphaGW / 6) *
          ((1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) * Real.exp (-alpha0 * (1 - γ)) +
            Real.exp (-2 * alpha0 * (1 - γ))) * ((2 + γ) / (1 + γ))) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hagw (by norm_num)) hterm_nn
    _ = alphaGW / 6 *
          (1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) * Real.exp (-alpha0 * (1 - γ)) +
            Real.exp (-2 * alpha0 * (1 - γ))) *
          ((2 + γ) / (1 + γ)) := by ring
