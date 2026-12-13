-- Prove2me | solution 1 for RefractedLevy2010.Bridges.lowerTranslationDensityLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:45:02.442503+00:00
-- url     : https://prove2.me/submissions/8f27ce9f-1063-4f15-9240-67f46ed6930d

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_27.hex_04.Thm_RefractedLevy2010_Bridges_translatedDownDensityExact
import Theorems.hex_c1.hex_c0.Thm_RefractedLevy2010_Bridges_fullDensityFromTranslationLimit
import Theorems.hex_f7.hex_74.Thm_RefractedLevy2010_Bridges_shiftedDerivativeTailFromLower
import Theorems.hex_46.hex_a6.Thm_RefractedLevy2010_Bridges_refractedKernelNonnegative

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology Classical
noncomputable section

theorem solution (W V : ℝ → ℝ) (δ b x p r : ℝ) (hδ : 0 < δ) (hp : 0 < p) (hpr : p < r)
    (hW : Monotone W) (hWn : ∀ x, 0 ≤ W x)
    (hVn : ∀ x, 0 ≤ V x) (hV0 : ∀ x < 0, V x = 0)
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi 0))
    (an : ℕ → ℝ) (hAn : Tendsto an atTop atTop) (hPos : ∀ n, 0 < W (an n))
    (hNum : Tendsto (fun n => w W V δ (b+an n) (x+an n) 0/W (an n)) atTop (𝓝 (h V δ b p x)))
    (hDen : Tendsto (fun n => Real.exp (r*an n)/W (an n)*tailLaplace (deriv W) r (an n+b)) atTop
      (𝓝 (p*Real.exp ((p-r)*b)/(r-p)))) :
    (∀ y, Tendsto (fun n => downDensity W V δ (b+an n) r (x+an n) (y+an n)) atTop
      (𝓝 (fullDensity W V δ b p r x y))) ∧
    ∀ l u : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y ∈ Icc l u,
      downDensity W V δ (b+an n) r (x+an n) (y+an n) ≤ C := by
  let s := p*Real.exp ((p-r)*b)/(r-p)
  have hs : 0 < s := div_pos (mul_pos hp (Real.exp_pos _)) (sub_pos.mpr hpr)
  let R (n : ℕ) := (w W V δ (b+an n) (x+an n) 0/W (an n))/
    (Real.exp (r*an n)/W (an n)*tailLaplace (deriv W) r (an n+b))
  let F (y : ℝ) := if b ≤ y then Real.exp (-r*y)/δ else tailLaplace (fun z => deriv W (z-y)) r b
  have hR : Tendsto R atTop (𝓝 (h V δ b p x/s)) := hNum.div hDen hs.ne'
  have hEq (n : ℕ) (y : ℝ) :
      downDensity W V δ (b+an n) r (x+an n) (y+an n) =
        if 0 ≤ y+an n then R n*F y-kernel W V δ b x y else 0 := by
    simpa only [add_comm b (an n),R,F] using
      Bridges.translatedDownDensityExact W V δ b x y r (an n) (hPos n).ne' hI
  constructor
  · intro y
    have H := (hR.mul_const (F y)).sub_const (kernel W V δ b x y)
    have hEq' : h V δ b p x/s*F y-kernel W V δ b x y =
        fullDensity W V δ b p r x y :=
      Bridges.fullDensityFromTranslationLimit W V δ b p r x y hp hpr
    rw [hEq'] at H
    refine H.congr' ?_
    filter_upwards [(tendsto_atTop.mp hAn) (-y)] with n hn
    rw [hEq,if_pos (by linarith : 0 ≤ y+an n)]
  · intro l u
    have hr0 : 0 ≤ r := (hp.trans hpr).le
    let M := Real.exp (-r*l)*(1/δ+tailLaplace (deriv W) r 0)
    let A := |h V δ b p x/s|+1
    have hTail0 : 0 ≤ tailLaplace (deriv W) r 0 := integral_nonneg (fun _ =>
      mul_nonneg (Real.exp_pos _).le hW.deriv_nonneg)
    have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (add_nonneg (div_nonneg zero_le_one hδ.le) hTail0)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    refine ⟨A*M,mul_nonneg hA hM,?_⟩
    filter_upwards [(tendsto_order.mp hR.abs).2 A (by dsimp [A]; linarith)] with n hn
    intro y hy
    rw [hEq]
    split
    · have hF (y : ℝ) (hy : l ≤ y) : 0 ≤ F y ∧ F y ≤ M := by
        by_cases hby : b ≤ y
        · dsimp only [F,M]
          rw [if_pos hby,mul_add]
          exact ⟨div_nonneg (Real.exp_pos _).le hδ.le,
            ((div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy
              (neg_nonpos.mpr hr0))) hδ.le).trans_eq (mul_one_div _ _).symm).trans
              (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hTail0))⟩
        · dsimp only [F,M]
          rw [if_neg hby,mul_add]
          exact ⟨integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le hW.deriv_nonneg),
            (Bridges.shiftedDerivativeTailFromLower W r b y l hr0 hy (le_of_not_ge hby) hW hI).2.trans
              (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (div_nonneg zero_le_one hδ.le)))⟩
      have hK := Bridges.refractedKernelNonnegative W V δ b x y hδ.le hW hWn hVn hV0
      exact (sub_le_self _ hK).trans (mul_le_mul ((le_abs_self (R n)).trans hn.le)
        (hF y hy.1).2 (hF y hy.1).1 hA)
    · exact mul_nonneg hA hM
