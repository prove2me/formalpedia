-- Prove2me | solution 1 for ReputationExit.posterior_cdf_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:46:42.676536+00:00
-- url     : https://prove2.me/submissions/480e7daa-0416-4d80-9890-987b6ef0fcfe

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

noncomputable section

/-- The relative distortion of the prior under a translation by `h`, after removing the linear
trend `b`. -/
def shiftDist (G : RegimeGame) (h b θ : ℝ) : ℝ := G.p (θ + h) / (Real.exp (b * h) * G.p θ) - 1

lemma shift_set_integral (F : ℝ → ℝ) (a h : ℝ) :
    ∫ θ in Iic (a - h), F (θ + h) = ∫ θ in Iic a, F θ := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  have e : (Iic (a - h)).indicator (fun θ => F (θ + h)) =
      fun θ => (Iic a).indicator F (θ + h) := by
    funext θ
    by_cases hθ : θ ≤ a - h
    · rw [indicator_of_mem (show θ ∈ Iic (a - h) from hθ),
        indicator_of_mem (show θ + h ∈ Iic a from by simp only [mem_Iic]; linarith)]
    · rw [indicator_of_notMem (show θ ∉ Iic (a - h) from hθ),
        indicator_of_notMem (show θ + h ∉ Iic a from by simp only [mem_Iic]; push Not at hθ ⊢; linarith)]
  rw [e, integral_add_right_eq_self (fun θ => (Iic a).indicator F θ) h]

/-- **Posterior at a shifted signal.** The posterior distribution function at the signal `y + h`
is the posterior at `y`, reweighted by `1 + g` with `g = shiftDist`, evaluated at `a - h`. -/
theorem cdf_shift_main (G : RegimeGame) {ς : ℝ} (hppos : ∀ x, 0 < G.p x) (y h a b : ℝ) :
    G.condCdfTheta ς (y + h) a =
      (∫ θ in Iic (a - h), G.postWeight ς y θ * (1 + shiftDist G h b θ)) /
        (∫ θ, G.postWeight ς y θ * (1 + shiftDist G h b θ)) := by
  set E := Real.exp (b * h) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have key : ∀ θ, G.postWeight ς y θ * (1 + shiftDist G h b θ) =
      G.postWeight ς (y + h) (θ + h) / E := by
    intro θ
    unfold RegimeGame.postWeight shiftDist
    have hp := (hppos θ).ne'
    rw [show y + h - (θ + h) = y - θ by ring]
    rw [hE]
    field_simp
    ring_nf
  simp_rw [key]
  rw [integral_div, integral_div, shift_set_integral (fun θ => G.postWeight ς (y + h) θ) a h,
    integral_add_right_eq_self (fun θ => G.postWeight ς (y + h) θ) h]
  unfold RegimeGame.condCdfTheta RegimeGame.postDensity
  rw [integral_div]
  by_cases hZ : ∫ t, G.postWeight ς (y + h) t = 0
  · rw [hZ]; simp
  · field_simp

/-- `|e^x - 1| ≤ 2|x|` for `|x| ≤ 1`. -/
lemma abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1| ≤ 2 * |x| := by
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx ⊢
    rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have := Real.exp_bound' (x := x) h0 hx (n := 1) (by norm_num)
    have h2 : Real.exp x ≤ 1 + x + x ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg h0]; exact hx)
      have h3 := le_abs_self (Real.exp x - 1 - x)
      linarith
    nlinarith
  · rw [abs_of_nonpos h0] at hx ⊢
    rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h0])]
    linarith [Real.add_one_le_exp x]

end

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution (G : RegimeGame) {ς : ℝ} (hppos : ∀ x, 0 < G.p x) (y h a b : ℝ) :
    G.condCdfTheta ς (y + h) a =
      (∫ θ in Iic (a - h), G.postWeight ς y θ * (1 + (G.p (θ + h) / (Real.exp (b * h) * G.p θ) - 1))) /
        (∫ θ, G.postWeight ς y θ * (1 + (G.p (θ + h) / (Real.exp (b * h) * G.p θ) - 1))) :=
  ReputationExit.cdf_shift_main G hppos y h a b
