-- Prove2me | solution 1 for CumulantFermion.lemma_4_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:49:44.998591+00:00
-- url     : https://prove2.me/submissions/5b18a616-9c4e-47e5-8f2b-255807d7395c

import Mathlib
import Definitions.hex_bc.hex_e2.Def_CumulantFermion_DetBound

set_option autoImplicit false

noncomputable section

open Complex Metric MeasureTheory
open scoped Real

namespace L413Aux

/-- Geometric expansion of the Cauchy kernel on an inner circle. -/
theorem inner_hasSum {f : ℂ → ℂ} {r : ℝ} {w : ℂ} (hf : ContinuousOn f (sphere 0 r)) (hr : 0 < r)
    (hw : r < ‖w‖) :
    HasSum (fun n : ℕ => ∮ z in C(0, r), (z / w) ^ n • w⁻¹ • f z)
      (∮ z in C(0, r), (w - z)⁻¹ • f z) := by
  have hw0 : 0 < ‖w‖ := hr.trans hw
  have hcont : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.comp_continuous (continuous_circleMap 0 r) (fun θ => circleMap_mem_sphere 0 hr.le θ)
  have hrw : r / ‖w‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨div_nonneg hr.le hw0.le, (div_lt_one hw0).2 hw⟩
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n θ => ‖f (circleMap 0 r θ)‖ * (r / ‖w‖) ^ n * (r * ‖w‖⁻¹)) (fun n => ?_) (fun n => ?_)
      ?_ ?_ ?_
  · simp only [deriv_circleMap]
    have h1 : Continuous (fun θ : ℝ => circleMap 0 r θ * I) :=
      (continuous_circleMap 0 r).mul continuous_const
    have h2 : Continuous (fun θ : ℝ => (circleMap 0 r θ / w) ^ n) :=
      ((continuous_circleMap 0 r).div_const w).pow n
    have h3 : Continuous (fun θ : ℝ => w⁻¹ • f (circleMap 0 r θ)) :=
      (continuous_const (y := w⁻¹)).smul hcont
    have h4 : Continuous (fun θ : ℝ => (circleMap 0 r θ * I) •
        ((circleMap 0 r θ / w) ^ n • w⁻¹ • f (circleMap 0 r θ))) := h1.smul (h2.smul h3)
    exact h4.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun θ _ => ?_
    simp only [deriv_circleMap, norm_smul, norm_mul, norm_pow, norm_div, norm_circleMap_zero,
      abs_of_pos hr, Complex.norm_I, norm_inv, mul_one]
    rw [le_iff_eq_or_lt]
    left
    ring
  · exact Filter.Eventually.of_forall fun _ _ =>
      ((summable_geometric_of_lt_one hrw.1 hrw.2).mul_left _).mul_right _
  · have hs : ∀ θ : ℝ, ∑' n : ℕ, ‖f (circleMap 0 r θ)‖ * (r / ‖w‖) ^ n * (r * ‖w‖⁻¹) =
        ‖f (circleMap 0 r θ)‖ * (1 - r / ‖w‖)⁻¹ * (r * ‖w‖⁻¹) := by
      intro θ
      rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hrw.1 hrw.2]
    simp only [hs]
    exact ((hcont.norm.mul continuous_const).mul continuous_const).intervalIntegrable _ _
  · refine Filter.Eventually.of_forall fun θ _ => ?_
    have hz : ‖circleMap 0 r θ / w‖ < 1 := by
      rw [norm_div, norm_circleMap_zero, abs_of_pos hr]
      exact (div_lt_one hw0).2 hw
    have hne : w - circleMap 0 r θ ≠ 0 := by
      intro h
      have : ‖circleMap 0 r θ‖ = ‖w‖ := by rw [sub_eq_zero.mp h]
      rw [norm_circleMap_zero, abs_of_pos hr] at this
      exact absurd this (ne_of_lt hw)
    have hw' : w ≠ 0 := norm_pos_iff.mp hw0
    have hg := hasSum_geometric_of_norm_lt_one hz
    have key : (1 - circleMap 0 r θ / w)⁻¹ * w⁻¹ = (w - circleMap 0 r θ)⁻¹ := by
      field_simp
    refine HasSum.const_smul _ ?_
    simp only [smul_eq_mul]
    have := (hg.mul_right (w⁻¹ * f (circleMap 0 r θ)))
    rw [← key, mul_assoc]
    convert this using 1

end L413Aux

namespace L413Aux

lemma sphere_ne {R : ℝ} (hR : 0 ≤ R) (hR1 : R ≠ 1) {w0 : ℂ} (hw0 : ‖w0‖ = 1) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) R) : z ≠ w0 := by
  intro h
  rw [mem_sphere_zero_iff_norm, h, hw0] at hz
  exact hR1 hz.symm

/-- Cauchy's formula on the annulus `ρ⁻¹ ≤ |w| ≤ ρ`, at a point of the unit circle. -/
lemma annulus_formula {g : ℂ → ℂ} {ρ : ℝ} (hρ : 1 < ρ)
    (hg : ∀ w : ℂ, ρ⁻¹ ≤ ‖w‖ → ‖w‖ ≤ ρ → DifferentiableAt ℂ g w) (w0 : ℂ) (hw0 : ‖w0‖ = 1) :
    g w0 = (2 * π * I)⁻¹ • (∮ z in C(0, ρ), (z - w0)⁻¹ • g z) +
      (2 * π * I)⁻¹ • ∮ z in C(0, ρ⁻¹), (w0 - z)⁻¹ • g z := by
  have hρ0 : 0 < ρ := by linarith
  have hρi : 0 < ρ⁻¹ := inv_pos.mpr hρ0
  have hρi1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hle : ρ⁻¹ ≤ ρ := by linarith
  have hann : ∀ z ∈ closedBall (0 : ℂ) ρ \ ball 0 ρ⁻¹, ρ⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ ρ := by
    intro z hz
    rw [Set.mem_diff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
    exact ⟨hz.2, hz.1⟩
  have hw0ann : ρ⁻¹ ≤ ‖w0‖ ∧ ‖w0‖ ≤ ρ := by rw [hw0]; constructor <;> linarith
  have key := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hρi hle
    (f := dslope g w0) (s := {w0}) (Set.countable_singleton w0)
    (by
      intro z hz
      obtain ⟨h1, h2⟩ := hann z hz
      by_cases hzw : z = w0
      · subst hzw
        exact (continuousAt_dslope_same.mpr (hg z h1 h2)).continuousWithinAt
      · exact ((continuousAt_dslope_of_ne hzw).mpr (hg z h1 h2).continuousAt).continuousWithinAt)
    (by
      intro z hz
      have hz1 : z ∈ closedBall (0 : ℂ) ρ \ ball 0 ρ⁻¹ := by
        rw [Set.mem_diff, Set.mem_diff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hz
        rw [Set.mem_diff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
        exact ⟨hz.1.1.le, hz.1.2.le⟩
      obtain ⟨h1, h2⟩ := hann z hz1
      exact (differentiableAt_dslope_of_ne (fun h => hz.2 h)).mpr (hg z h1 h2))
  -- continuity of `g` on the two circles
  have hgc : ∀ R : ℝ, ρ⁻¹ ≤ R → R ≤ ρ → ContinuousOn g (sphere (0 : ℂ) R) := by
    intro R h1 h2 z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact (hg z (hz ▸ h1) (hz ▸ h2)).continuousAt.continuousWithinAt
  have hkc : ∀ R : ℝ, 0 ≤ R → R ≠ 1 → ContinuousOn (fun z : ℂ => (z - w0)⁻¹) (sphere (0 : ℂ) R) := by
    intro R hR hR1 z hz
    have hne : z - w0 ≠ 0 := sub_ne_zero.mpr (sphere_ne hR hR1 hw0 hz)
    exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).continuousWithinAt
  have hint : ∀ R : ℝ, ρ⁻¹ ≤ R → R ≤ ρ → R ≠ 1 →
      (∮ z in C(0, R), dslope g w0 z) =
        (∮ z in C(0, R), (z - w0)⁻¹ • g z) - (∮ z in C(0, R), (z - w0)⁻¹) • g w0 := by
    intro R h1 h2 hR1
    have hR : 0 ≤ R := hρi.le.trans h1
    rw [circleIntegral.integral_congr hR (g := fun z => (z - w0)⁻¹ • g z - (z - w0)⁻¹ • g w0)]
    · rw [circleIntegral.integral_sub, circleIntegral.integral_smul_const]
      · exact ((hkc R hR hR1).smul (hgc R h1 h2)).circleIntegrable hR
      · exact ((hkc R hR hR1).smul continuousOn_const).circleIntegrable hR
    · intro z hz
      simp only
      rw [dslope_of_ne _ (sphere_ne hR hR1 hw0 hz), slope_def_module, smul_sub]
  have hout := hint ρ hle le_rfl (ne_of_gt hρ)
  have hin := hint ρ⁻¹ le_rfl hle (ne_of_lt hρi1)
  rw [circleIntegral.integral_sub_inv_of_mem_ball (by
    rw [mem_ball_zero_iff, hw0]; exact hρ)] at hout
  have hzero : (∮ z in C(0, ρ⁻¹), (z - w0)⁻¹) = 0 := by
    apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρi.le
      Set.countable_empty
    · intro z hz
      have hne : z - w0 ≠ 0 := by
        intro h
        rw [mem_closedBall_zero_iff, sub_eq_zero.mp h, hw0] at hz
        linarith
      exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).continuousWithinAt
    · intro z hz
      have hne : z - w0 ≠ 0 := by
        intro h
        rw [Set.mem_diff, mem_ball_zero_iff, sub_eq_zero.mp h, hw0] at hz
        linarith [hz.1]
      exact ((differentiableAt_id.sub (differentiableAt_const _)).inv hne)
  rw [hzero, zero_smul, sub_zero] at hin
  rw [key, hin] at hout
  have hneg : (∮ z in C(0, ρ⁻¹), (w0 - z)⁻¹ • g z) = -∮ z in C(0, ρ⁻¹), (z - w0)⁻¹ • g z := by
    have : (fun z => (w0 - z)⁻¹ • g z) = fun z => (-1 : ℂ) • ((z - w0)⁻¹ • g z) := by
      funext z
      rw [← neg_sub, inv_neg, neg_smul, neg_smul, one_smul]
    rw [this, circleIntegral.integral_smul, neg_smul, one_smul]
  rw [hneg]
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  simp only [smul_eq_mul] at hout ⊢
  set A := ∮ z in C(0, ρ), (z - w0)⁻¹ * g z
  set B := ∮ z in C(0, ρ⁻¹), (z - w0)⁻¹ * g z
  calc g w0 = (2 * π * I)⁻¹ * ((2 * π * I) * g w0) := by field_simp
    _ = (2 * π * I)⁻¹ * (A - B) := by rw [hout]; ring
    _ = (2 * π * I)⁻¹ * A + (2 * π * I)⁻¹ * -B := by ring

end L413Aux

namespace L413Aux

variable {g : ℂ → ℂ} {ρ : ℝ}

/-- Outer coefficients. -/
def acoef (g : ℂ → ℂ) (ρ : ℝ) (n : ℕ) : ℂ := cauchyPowerSeries g 0 ρ n (fun _ => 1)

/-- Inner coefficients. -/
def bcoef (g : ℂ → ℂ) (ρ : ℝ) (n : ℕ) : ℂ :=
  (2 * π * I)⁻¹ • ∮ z in C(0, ρ⁻¹), z ^ n • g z

lemma cps_smul (n : ℕ) (w : ℂ) :
    cauchyPowerSeries g 0 ρ n (fun _ => w) = w ^ n * acoef g ρ n := by
  unfold acoef
  have := (cauchyPowerSeries g 0 ρ n).map_smul_univ (fun _ => w) (fun _ => (1 : ℂ))
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

lemma acoef_bound (hρ : 1 < ρ) (hg : ∀ w : ℂ, ρ⁻¹ ≤ ‖w‖ → ‖w‖ ≤ ρ → DifferentiableAt ℂ g w)
    (hb : ∀ w : ℂ, ρ⁻¹ ≤ ‖w‖ → ‖w‖ ≤ ρ → ‖g w‖ ≤ 1) (n : ℕ) :
    ‖acoef g ρ n‖ ≤ (ρ ^ n)⁻¹ := by
  have hρ0 : 0 < ρ := by linarith
  have hle : ρ⁻¹ ≤ ρ := by
    have := inv_lt_one_of_one_lt₀ hρ
    linarith
  unfold acoef
  have h1 := (cauchyPowerSeries g 0 ρ n).le_opNorm (fun _ => (1 : ℂ))
  simp only [norm_one, Finset.prod_const_one, mul_one] at h1
  have h2 := norm_cauchyPowerSeries_le g 0 ρ n
  have hcirc : ∀ θ : ℝ, ‖g (circleMap 0 ρ θ)‖ ≤ 1 := by
    intro θ
    have hn : ‖circleMap 0 ρ θ‖ = ρ := by rw [norm_circleMap_zero, abs_of_pos hρ0]
    exact hb _ (by rw [hn]; exact hle) (by rw [hn])
  have h3 : ∫ θ in (0 : ℝ)..2 * π, ‖g (circleMap 0 ρ θ)‖ ≤ 2 * π := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2 * π) (C := 1) (f := fun θ => ‖g (circleMap 0 ρ θ)‖)
      (fun θ _ => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hcirc θ)
    rw [sub_zero, abs_of_pos Real.two_pi_pos, one_mul] at this
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact this)
  calc ‖cauchyPowerSeries g 0 ρ n fun _ => 1‖ ≤ ‖cauchyPowerSeries g 0 ρ n‖ := h1
    _ ≤ ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖g (circleMap 0 ρ θ)‖) * |ρ|⁻¹ ^ n := h2
    _ ≤ ((2 * π)⁻¹ * (2 * π)) * |ρ|⁻¹ ^ n := by
        gcongr
    _ = (ρ ^ n)⁻¹ := by
        rw [inv_mul_cancel₀ (by positivity), one_mul, abs_of_pos hρ0, inv_pow]

lemma bcoef_bound (hρ : 1 < ρ) (hb : ∀ w : ℂ, ρ⁻¹ ≤ ‖w‖ → ‖w‖ ≤ ρ → ‖g w‖ ≤ 1) (n : ℕ) :
    ‖bcoef g ρ n‖ ≤ (ρ ^ (n + 1))⁻¹ := by
  have hρ0 : 0 < ρ := by linarith
  have hρi : 0 < ρ⁻¹ := inv_pos.mpr hρ0
  have hle : ρ⁻¹ ≤ ρ := by
    have := inv_lt_one_of_one_lt₀ hρ
    linarith
  unfold bcoef
  have hI : ∀ z ∈ sphere (0 : ℂ) ρ⁻¹, ‖z ^ n • g z‖ ≤ (ρ⁻¹) ^ n * 1 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [norm_smul, norm_pow, hz]
    exact mul_le_mul_of_nonneg_left (hb z (hz ▸ le_rfl) (hz ▸ hle)) (by positivity)
  have h := circleIntegral.norm_integral_le_of_norm_le_const hρi.le hI
  rw [norm_smul]
  have hn2 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hn2]
  calc (2 * π)⁻¹ * ‖∮ z in C(0, ρ⁻¹), z ^ n • g z‖ ≤ (2 * π)⁻¹ * (2 * π * ρ⁻¹ * ((ρ⁻¹) ^ n * 1)) := by
        gcongr
    _ = (ρ ^ (n + 1))⁻¹ := by
        rw [mul_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
          ← pow_succ', inv_pow]

end L413Aux

namespace L413Aux

variable {g : ℂ → ℂ} {ρ : ℝ}

lemma expansion (hρ : 1 < ρ) (hg : ∀ w : ℂ, ρ⁻¹ ≤ ‖w‖ → ‖w‖ ≤ ρ → DifferentiableAt ℂ g w)
    (w0 : ℂ) (hw0 : ‖w0‖ = 1) :
    HasSum (fun n => w0 ^ n * acoef g ρ n + (w0⁻¹) ^ (n + 1) * bcoef g ρ n) (g w0) := by
  have hρ0 : 0 < ρ := by linarith
  have hρi : 0 < ρ⁻¹ := inv_pos.mpr hρ0
  have hρi1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hle : ρ⁻¹ ≤ ρ := by linarith
  have hgc : ∀ R : ℝ, ρ⁻¹ ≤ R → R ≤ ρ → ContinuousOn g (sphere (0 : ℂ) R) := by
    intro R h1 h2 z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact (hg z (hz ▸ h1) (hz ▸ h2)).continuousAt.continuousWithinAt
  have hout := hasSum_cauchyPowerSeries_integral (f := g) (c := 0) (R := ρ) (w := w0)
    ((hgc ρ hle le_rfl).circleIntegrable hρ0.le) (by rw [hw0]; exact hρ)
  simp only [cps_smul, zero_add] at hout
  have hin := (inner_hasSum (f := g) (r := ρ⁻¹) (w := w0) (hgc ρ⁻¹ le_rfl hle) hρi
    (by rw [hw0]; exact hρi1)).const_smul ((2 * π * I : ℂ)⁻¹)
  have hterm : ∀ n : ℕ, (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, ρ⁻¹), (z / w0) ^ n • w0⁻¹ • g z =
      (w0⁻¹) ^ (n + 1) * bcoef g ρ n := by
    intro n
    have : (fun z => (z / w0) ^ n • w0⁻¹ • g z) = fun z => (w0⁻¹) ^ (n + 1) • (z ^ n • g z) := by
      funext z
      simp only [smul_eq_mul]
      rw [div_eq_mul_inv, mul_pow, pow_succ]
      ring
    rw [this, circleIntegral.integral_smul]
    unfold bcoef
    rw [smul_comm, smul_eq_mul]
  simp only [hterm] at hin
  rw [annulus_formula hρ hg w0 hw0]
  exact hout.add hin

/-- The Chebyshev (cosine) expansion on the unit circle, for a symmetric `g`. -/
lemma cos_expansion (hρ : 1 < ρ) (hg : ∀ w : ℂ, ρ⁻¹ ≤ ‖w‖ → ‖w‖ ≤ ρ → DifferentiableAt ℂ g w)
    (hsym : ∀ w : ℂ, g w⁻¹ = g w) (θ : ℝ) :
    HasSum (fun n : ℕ => (Real.cos (n * θ) : ℂ) * acoef g ρ n +
      (Real.cos ((n + 1 : ℕ) * θ) : ℂ) * bcoef g ρ n) (g (exp (θ * I))) := by
  set w0 := exp (θ * I) with hw0def
  have hw0 : ‖w0‖ = 1 := by rw [hw0def, Complex.norm_exp_ofReal_mul_I]
  have hw0' : ‖w0⁻¹‖ = 1 := by rw [norm_inv, hw0, inv_one]
  have h1 := expansion hρ hg w0 hw0
  have h2 := expansion hρ hg w0⁻¹ hw0'
  rw [hsym, inv_inv] at h2
  have h3 := (h1.add h2).div_const 2
  rw [← two_mul, mul_div_cancel_left₀ _ two_ne_zero] at h3
  have hc : ∀ k : ℕ, (Real.cos (k * θ) : ℂ) = (w0 ^ k + (w0⁻¹) ^ k) / 2 := by
    intro k
    rw [hw0def, ← Complex.exp_nat_mul, inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg,
      Complex.ofReal_cos, Complex.cos]
    push_cast
    congr 1
    congr 1
    · ring_nf
    · ring_nf
  have hfun : (fun n : ℕ => (Real.cos (n * θ) : ℂ) * acoef g ρ n +
      (Real.cos ((n + 1 : ℕ) * θ) : ℂ) * bcoef g ρ n) =
      fun n => (w0 ^ n * acoef g ρ n + (w0⁻¹) ^ (n + 1) * bcoef g ρ n +
        ((w0⁻¹) ^ n * acoef g ρ n + w0 ^ (n + 1) * bcoef g ρ n)) / 2 := by
    funext n
    rw [hc n, hc (n + 1)]
    ring
  rw [hfun]
  exact h3

end L413Aux

namespace L413Aux

lemma tail_le (u : ℕ → ℝ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (d M : ℕ)
    (hu : ∀ k, |u k| ≤ r ^ (k + d)) :
    Summable u ∧ |∑' k, u (k + M)| ≤ r ^ (M + d) / (1 - r) := by
  have hgeo : Summable (fun k : ℕ => r ^ (k + d)) := by
    simp only [pow_add]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_right _
  have hs : Summable u := Summable.of_norm_bounded hgeo (fun k => by rw [Real.norm_eq_abs]; exact hu k)
  refine ⟨hs, ?_⟩
  have hsM : Summable (fun k => u (k + M)) := (summable_nat_add_iff M).mpr hs
  have hgeoM : Summable (fun k : ℕ => r ^ (k + M + d)) := by
    simp only [pow_add]
    exact ((summable_geometric_of_lt_one hr0 hr1).mul_right _).mul_right _
  calc |∑' k, u (k + M)| = ‖∑' k, u (k + M)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖u (k + M)‖ := norm_tsum_le_tsum_norm (hsM.norm)
    _ ≤ ∑' k, r ^ (k + M + d) := by
        refine Summable.tsum_le_tsum (fun k => ?_) hsM.norm hgeoM
        rw [Real.norm_eq_abs]
        exact hu (k + M)
    _ = r ^ (M + d) / (1 - r) := by
        have : (fun k : ℕ => r ^ (k + M + d)) = fun k => r ^ k * r ^ (M + d) := by
          funext k; rw [← pow_add]; ring_nf
        rw [this, tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]
        field_simp

lemma natDegree_cheb (c : ℝ) (k : ℕ) :
    ((Polynomial.Chebyshev.T ℝ k).comp (Polynomial.C c⁻¹ * Polynomial.X)).natDegree ≤ k := by
  refine (Polynomial.natDegree_comp_le).trans ?_
  have h1 : (Polynomial.C c⁻¹ * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h2 : (Polynomial.Chebyshev.T ℝ k).natDegree = k := by
    rw [Polynomial.Chebyshev.natDegree_T]
    simp
  rw [h2]
  calc k * (Polynomial.C c⁻¹ * Polynomial.X : Polynomial ℝ).natDegree ≤ k * 1 :=
        Nat.mul_le_mul_left _ h1
    _ = k := mul_one k

lemma eval_cheb (c : ℝ) (hc : 0 < c) (k : ℕ) (θ : ℝ) :
    ((Polynomial.Chebyshev.T ℝ k).comp (Polynomial.C c⁻¹ * Polynomial.X)).eval (c * Real.cos θ) =
      Real.cos (k * θ) := by
  rw [Polynomial.eval_comp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have := Polynomial.Chebyshev.T_real_cos θ (k : ℤ)
  simpa using this

/-- The polynomial approximation from the cosine expansion. -/
lemma cheb_poly (c ρ : ℝ) (hc : 0 < c) (hρ : 1 < ρ) (g : ℂ → ℂ)
    (hg : ∀ w : ℂ, ρ⁻¹ ≤ ‖w‖ → ‖w‖ ≤ ρ → DifferentiableAt ℂ g w)
    (hb : ∀ w : ℂ, ρ⁻¹ ≤ ‖w‖ → ‖w‖ ≤ ρ → ‖g w‖ ≤ 1)
    (hsym : ∀ w : ℂ, g w⁻¹ = g w) (F : ℝ → ℝ)
    (hF : ∀ θ : ℝ, (g (exp (θ * I))).re = F (c * Real.cos θ)) (N : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ N ∧
      ∀ x ∈ Set.Icc (-c) c, |F x - p.eval x| ≤ 2 * (ρ ^ N)⁻¹ / (ρ - 1) := by
  have hρ0 : 0 < ρ := by linarith
  set r := ρ⁻¹ with hr
  have hr0 : 0 ≤ r := (inv_pos.mpr hρ0).le
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hρ
  refine ⟨∑ k ∈ Finset.range (N + 1), Polynomial.C (acoef g ρ k).re *
      (Polynomial.Chebyshev.T ℝ k).comp (Polynomial.C c⁻¹ * Polynomial.X) +
    ∑ k ∈ Finset.range N, Polynomial.C (bcoef g ρ k).re *
      (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).comp (Polynomial.C c⁻¹ * Polynomial.X), ?_, ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ((natDegree_cheb c k).trans ?_)
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ((natDegree_cheb c (k + 1)).trans ?_)
      exact Finset.mem_range.mp hk
  · intro x hx
    have hxc : -1 ≤ x / c ∧ x / c ≤ 1 := by
      constructor
      · rw [le_div_iff₀ hc]; linarith [hx.1]
      · rw [div_le_iff₀ hc]; linarith [hx.2]
    set θ := Real.arccos (x / c) with hθ
    have hcos : c * Real.cos θ = x := by
      rw [hθ, Real.cos_arccos hxc.1 hxc.2]
      field_simp
    have hexp := cos_expansion hρ hg hsym θ
    have hre := Complex.hasSum_re hexp
    rw [hF θ, hcos] at hre
    set u : ℕ → ℝ := fun n => Real.cos (n * θ) * (acoef g ρ n).re with hu
    set v : ℕ → ℝ := fun n => Real.cos ((n + 1 : ℕ) * θ) * (bcoef g ρ n).re with hv
    have hre' : HasSum (fun n => u n + v n) (F x) := by
      convert hre using 1
      funext n
      simp only [hu, hv, Complex.add_re, Complex.re_ofReal_mul]
    have hub : ∀ k, |u k| ≤ r ^ (k + 0) := by
      intro k
      rw [hu, abs_mul, add_zero, hr, inv_pow]
      calc |Real.cos (k * θ)| * |(acoef g ρ k).re| ≤ 1 * ‖acoef g ρ k‖ :=
            mul_le_mul (Real.abs_cos_le_one _) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
        _ ≤ (ρ ^ k)⁻¹ := by rw [one_mul]; exact acoef_bound hρ hg hb k
    have hvb : ∀ k, |v k| ≤ r ^ (k + 1) := by
      intro k
      rw [hv, abs_mul, hr, inv_pow]
      calc |Real.cos ((k + 1 : ℕ) * θ)| * |(bcoef g ρ k).re| ≤ 1 * ‖bcoef g ρ k‖ :=
            mul_le_mul (Real.abs_cos_le_one _) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
        _ ≤ (ρ ^ (k + 1))⁻¹ := by rw [one_mul]; exact bcoef_bound hρ hb k
    obtain ⟨hus, hut⟩ := tail_le u r hr0 hr1 0 (N + 1) hub
    obtain ⟨hvs, hvt⟩ := tail_le v r hr0 hr1 1 N hvb
    have hsum : F x = (∑' n, u n) + ∑' n, v n := by
      rw [← hre'.tsum_eq, hus.tsum_add hvs]
    have hpe : (∑ k ∈ Finset.range (N + 1), Polynomial.C (acoef g ρ k).re *
        (Polynomial.Chebyshev.T ℝ k).comp (Polynomial.C c⁻¹ * Polynomial.X) +
        ∑ k ∈ Finset.range N, Polynomial.C (bcoef g ρ k).re *
        (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).comp (Polynomial.C c⁻¹ * Polynomial.X)).eval x =
        (∑ k ∈ Finset.range (N + 1), u k) + ∑ k ∈ Finset.range N, v k := by
      rw [← hcos]
      simp only [Polynomial.eval_add, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, eval_cheb c hc, hu, hv]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hpe, hsum, ← hus.sum_add_tsum_nat_add (N + 1), ← hvs.sum_add_tsum_nat_add N]
    have e : (∑ i ∈ Finset.range (N + 1), u i + ∑' i, u (i + (N + 1))) +
        (∑ i ∈ Finset.range N, v i + ∑' i, v (i + N)) -
        ((∑ k ∈ Finset.range (N + 1), u k) + ∑ k ∈ Finset.range N, v k) =
        (∑' i, u (i + (N + 1))) + ∑' i, v (i + N) := by ring
    rw [e]
    have hfin : r ^ (N + 1 + 0) / (1 - r) + r ^ (N + 1) / (1 - r) = 2 * (ρ ^ N)⁻¹ / (ρ - 1) := by
      rw [add_zero, hr, inv_pow]
      have hρ1 : ρ - 1 ≠ 0 := by linarith
      have key : (ρ ^ (N + 1))⁻¹ / (1 - ρ⁻¹) = (ρ ^ N)⁻¹ / (ρ - 1) := by
        rw [pow_succ]
        field_simp
      rw [key]
      ring
    calc |(∑' i, u (i + (N + 1))) + ∑' i, v (i + N)|
        ≤ |∑' i, u (i + (N + 1))| + |∑' i, v (i + N)| := abs_add_le _ _
      _ ≤ r ^ (N + 1 + 0) / (1 - r) + r ^ (N + 1) / (1 - r) := add_le_add hut hvt
      _ = 2 * (ρ ^ N)⁻¹ / (ρ - 1) := hfin

end L413Aux

namespace L413Aux

/-- On the strip `|γ Im z| ≤ π/2`, `1 + e^{γz}` is bounded below. -/
lemma strip_bound (γ σ : ℝ) (hσ : (0 ≤ σ ∧ σ ≤ γ) ∨ (γ ≤ σ ∧ σ ≤ 0)) (z : ℂ)
    (hz : |γ * z.im| ≤ π / 2) :
    1 + exp (γ * z) ≠ 0 ∧ ‖exp (σ * z) / (1 + exp (γ * z))‖ ≤ 1 := by
  set u := γ * z.re with hu
  set v := γ * z.im with hv
  have hcos : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le v], by
    linarith [le_abs_self v]⟩
  have hexp : exp (γ * z) = (Real.exp u : ℂ) * (Real.cos v + Real.sin v * I) := by
    have : (γ : ℂ) * z = (u : ℂ) + (v : ℂ) * I := by
      apply Complex.ext <;> simp [hu, hv]
    rw [this, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hre : (1 + exp (γ * z)).re = 1 + Real.exp u * Real.cos v := by
    rw [hexp]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    ring
  have him : (1 + exp (γ * z)).im = Real.exp u * Real.sin v := by
    rw [hexp]
    simp only [Complex.add_re, Complex.one_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    ring
  have hnormsq : ‖1 + exp (γ * z)‖ ^ 2 = (1 + Real.exp u * Real.cos v) ^ 2 +
      (Real.exp u * Real.sin v) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hlow1 : 1 ≤ ‖1 + exp (γ * z)‖ := by
    have h1 : 1 ≤ (1 + exp (γ * z)).re := by
      rw [hre]; nlinarith [Real.exp_pos u]
    exact h1.trans (Complex.re_le_norm _)
  have hlow2 : Real.exp u ≤ ‖1 + exp (γ * z)‖ := by
    have hsq : Real.exp u ^ 2 ≤ ‖1 + exp (γ * z)‖ ^ 2 := by
      rw [hnormsq]
      have := Real.sin_sq_add_cos_sq v
      nlinarith [Real.exp_pos u, mul_nonneg (Real.exp_pos u).le hcos]
    exact (pow_le_pow_iff_left₀ (Real.exp_pos u).le (norm_nonneg _) two_ne_zero).mp hsq
  have hne : 1 + exp (γ * z) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlow1
    linarith
  refine ⟨hne, ?_⟩
  rw [norm_div, div_le_one (by positivity)]
  have hnum : ‖exp (σ * z)‖ = Real.exp (σ * z.re) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  rw [hnum]
  rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hzr : z.re ≤ 0
    · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos h1 hzr)).trans hlow1
    · push Not at hzr
      exact (Real.exp_le_exp.mpr (by rw [hu]; nlinarith)).trans hlow2
  · by_cases hzr : 0 ≤ z.re
    · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h2 hzr)).trans hlow1
    · push Not at hzr
      exact (Real.exp_le_exp.mpr (by rw [hu]; nlinarith)).trans hlow2

end L413Aux

namespace L413Aux

lemma rho_facts (β c : ℝ) (hβ : 0 < β) (hc : 0 < c) :
    1 < CumulantFermion.chebRho β c ∧
      CumulantFermion.chebRho β c - (CumulantFermion.chebRho β c)⁻¹ = π / (β * c) := by
  unfold CumulantFermion.chebRho
  set a := π / (2 * β * c) with ha
  have ha0 : 0 < a := by positivity
  have hsq : Real.pi ^ 2 / (4 * β ^ 2 * c ^ 2) = a ^ 2 := by rw [ha]; ring
  rw [hsq]
  have hs : 1 < Real.sqrt (1 + a ^ 2) := (Real.lt_sqrt zero_le_one).mpr (by nlinarith)
  have hss : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨by linarith, ?_⟩
  have hpos : 0 < a + Real.sqrt (1 + a ^ 2) := by linarith
  have hinv : (a + Real.sqrt (1 + a ^ 2))⁻¹ = Real.sqrt (1 + a ^ 2) - a := by
    apply inv_eq_of_mul_eq_one_right
    rw [show (a + Real.sqrt (1 + a ^ 2)) * (Real.sqrt (1 + a ^ 2) - a) =
      Real.sqrt (1 + a ^ 2) ^ 2 - a ^ 2 by ring, hss]
    ring
  rw [hinv, ha]
  field_simp
  ring

lemma strip_of_annulus (β c ρ : ℝ) (hβ : 0 < β) (hc : 0 < c) (hρ : 1 < ρ)
    (hρd : ρ - ρ⁻¹ = π / (β * c)) (w : ℂ) (h1 : ρ⁻¹ ≤ ‖w‖) (h2 : ‖w‖ ≤ ρ) :
    |β * ((c : ℂ) * (w + w⁻¹) / 2).im| ≤ π / 2 ∧ |(-β) * ((c : ℂ) * (w + w⁻¹) / 2).im| ≤ π / 2 := by
  have hρ0 : 0 < ρ := by linarith
  have ht : 0 < ‖w‖ := lt_of_lt_of_le (inv_pos.mpr hρ0) h1
  have hw0 : w ≠ 0 := norm_pos_iff.mp ht
  set t := ‖w‖ with htdef
  have him : ((c : ℂ) * (w + w⁻¹) / 2).im = c / 2 * (w.im * (1 - (t ^ 2)⁻¹)) := by
    have hns : Complex.normSq w = t ^ 2 := by rw [htdef, Complex.sq_norm]
    simp only [Complex.div_ofNat_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.add_im, Complex.inv_im, hns]
    ring
  have hb : |w.im * (1 - (t ^ 2)⁻¹)| ≤ ρ - ρ⁻¹ := by
    rw [abs_mul]
    have hwi : |w.im| ≤ t := Complex.abs_im_le_norm w
    have e : t * |1 - (t ^ 2)⁻¹| = |t - t⁻¹| := by
      rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
      congr 1
      field_simp
    have h3 : |t - t⁻¹| ≤ ρ - ρ⁻¹ := by
      have hti : t⁻¹ ≤ ρ := by
        rw [inv_le_comm₀ ht hρ0]; exact h1
      have hti2 : ρ⁻¹ ≤ t⁻¹ := by
        rw [inv_le_inv₀ hρ0 ht]; exact h2
      rw [abs_le]
      constructor <;> linarith
    calc |w.im| * |1 - (t ^ 2)⁻¹| ≤ t * |1 - (t ^ 2)⁻¹| :=
          mul_le_mul_of_nonneg_right hwi (abs_nonneg _)
      _ = |t - t⁻¹| := e
      _ ≤ ρ - ρ⁻¹ := h3
  have key : |β * ((c : ℂ) * (w + w⁻¹) / 2).im| ≤ π / 2 := by
    rw [him, abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos (by positivity : 0 < c / 2)]
    calc β * (c / 2 * |w.im * (1 - (t ^ 2)⁻¹)|) ≤ β * (c / 2 * (ρ - ρ⁻¹)) := by gcongr
      _ = π / 2 := by rw [hρd]; field_simp
  refine ⟨key, ?_⟩
  rw [neg_mul, abs_neg]
  exact key

lemma approx (β c : ℝ) (hβ : 0 < β) (hc : 0 < c) (γ σ : ℝ)
    (hσ : (0 ≤ σ ∧ σ ≤ γ) ∨ (γ ≤ σ ∧ σ ≤ 0))
    (hγ : ∀ w : ℂ, (CumulantFermion.chebRho β c)⁻¹ ≤ ‖w‖ → ‖w‖ ≤ CumulantFermion.chebRho β c →
      |γ * ((c : ℂ) * (w + w⁻¹) / 2).im| ≤ π / 2)
    (F : ℝ → ℝ) (hF : ∀ x : ℝ, F x = Real.exp (σ * x) / (1 + Real.exp (γ * x))) (N : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ N ∧
      ∀ x ∈ Set.Icc (-c) c, |F x - p.eval x| ≤
        2 * (CumulantFermion.chebRho β c ^ N)⁻¹ / (CumulantFermion.chebRho β c - 1) := by
  obtain ⟨hρ, _⟩ := rho_facts β c hβ hc
  set ρ := CumulantFermion.chebRho β c with hρdef
  set g : ℂ → ℂ := fun w => exp (σ * ((c : ℂ) * (w + w⁻¹) / 2)) /
    (1 + exp (γ * ((c : ℂ) * (w + w⁻¹) / 2))) with hgdef
  have hρ0 : 0 < ρ := by linarith
  apply cheb_poly c ρ hc hρ g
  · intro w h1 h2
    have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr hρ0) h1)
    have hz : DifferentiableAt ℂ (fun w : ℂ => (c : ℂ) * (w + w⁻¹) / 2) w :=
      ((differentiableAt_const _).mul (differentiableAt_id.add (differentiableAt_inv hw0))).div_const 2
    have hne := (strip_bound γ σ hσ _ (hγ w h1 h2)).1
    exact (((differentiableAt_const _).mul hz).cexp).div
      ((differentiableAt_const _).add (((differentiableAt_const _).mul hz).cexp)) hne
  · intro w h1 h2
    exact (strip_bound γ σ hσ _ (hγ w h1 h2)).2
  · intro w
    simp only [hgdef, inv_inv, add_comm w⁻¹ w]
  · intro θ
    have hz : (c : ℂ) * (exp (θ * I) + (exp (θ * I))⁻¹) / 2 = ((c * Real.cos θ : ℝ) : ℂ) := by
      rw [← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
      ring_nf
    simp only [hgdef, hz]
    rw [hF]
    rw [show (exp (σ * ((c * Real.cos θ : ℝ) : ℂ)) / (1 + exp (γ * ((c * Real.cos θ : ℝ) : ℂ))) : ℂ) =
      ((Real.exp (σ * (c * Real.cos θ)) / (1 + Real.exp (γ * (c * Real.cos θ))) : ℝ) : ℂ) by
        push_cast; rfl]
    rw [Complex.ofReal_re]

end L413Aux

open L413Aux in
theorem solution {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 < β) (hpos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖) (n : ℕ) :
    (∀ τ ∈ Set.Icc (-β) 0, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧
      ∀ x ∈ Set.Icc (-‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖) ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖,
        |CumulantFermion.fNeg β τ x - p.eval x| ≤
          2 * (CumulantFermion.chebRho β ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖ ^ n)⁻¹ /
            (CumulantFermion.chebRho β ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖ - 1)) ∧
    (∀ τ ∈ Set.Icc 0 β, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧
      ∀ x ∈ Set.Icc (-‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖) ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖,
        |CumulantFermion.fNonneg β τ x - p.eval x| ≤
          2 * (CumulantFermion.chebRho β ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖ ^ n)⁻¹ /
            (CumulantFermion.chebRho β ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖ - 1)) := by
  set c := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖ with hcdef
  obtain ⟨hρ, hρd⟩ := rho_facts β c hβ hpos
  have hstrip := strip_of_annulus β c (CumulantFermion.chebRho β c) hβ hpos hρ hρd
  constructor
  · intro τ hτ
    exact approx β c hβ hpos β (-τ) (Or.inl ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      (fun w h1 h2 => (hstrip w h1 h2).1) (CumulantFermion.fNeg β τ)
      (fun x => by unfold CumulantFermion.fNeg; ring_nf) n
  · intro τ hτ
    exact approx β c hβ hpos (-β) (-τ) (Or.inr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      (fun w h1 h2 => (hstrip w h1 h2).2) (CumulantFermion.fNonneg β τ)
      (fun x => by unfold CumulantFermion.fNonneg; ring_nf) n
