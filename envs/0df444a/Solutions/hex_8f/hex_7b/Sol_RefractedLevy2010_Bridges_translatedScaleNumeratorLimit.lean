-- Prove2me | solution 1 for RefractedLevy2010.Bridges.translatedScaleNumeratorLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:45:02.497107+00:00
-- url     : https://prove2.me/submissions/b3bf4ea1-6dfb-44d8-94c4-456708cdfd6e

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_4d.hex_ff.Thm_RefractedLevy2010_Bridges_uniformWeightedDerivativeLimit
import Theorems.hex_53.hex_b1.Thm_RefractedLevy2010_Bridges_reflectedAbsolutelyContinuous

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology
noncomputable section
set_option maxHeartbeats 750000

theorem solution (W V : ℝ → ℝ) (δ b x p : ℝ)
    (Wn : ℕ → ℝ) (hWpos : ∀ n, 0 < W (Wn n)) (hWmon : Monotone W)
    (hWc : b ≤ x → ∀ n, AbsolutelyContinuousOnInterval W (Wn n+b) (Wn n+x))
    (hV0 : ∀ z < 0, V z = 0)
    (hVc : b ≤ x → AbsolutelyContinuousOnInterval V 0 (x-b))
    (hPt : ∀ z, Tendsto (fun n => W (Wn n+z)/W (Wn n)) atTop (𝓝 (Real.exp (p*z))))
    (hU : TendstoUniformlyOn (fun n z => W (Wn n+z)/W (Wn n))
      (fun z => Real.exp (p*z)) atTop (Icc b x)) :
    Tendsto (fun n => w W V δ (b+Wn n) (x+Wn n) 0/W (Wn n)) atTop (𝓝 (h V δ b p x)) := by
  let F (z : ℝ) := Real.exp (p*z)
  let G (z : ℝ) := V (x-z)
  let Fn (n : ℕ) (z : ℝ) := W (Wn n+z)/W (Wn n)
  have hNum (n : ℕ) : w W V δ (b+Wn n) (x+Wn n) 0/W (Wn n) =
      Fn n x + δ*∫ z in b..x, G z*deriv (Fn n) z := by
    let K (z : ℝ) := V (x+Wn n-z)*deriv W z
    have he (z : ℝ) : K (z+Wn n) = V (x-z)*deriv W (Wn n+z) := by
      dsimp [K]
      rw [show x+Wn n-(z+Wn n)=x-z from by ring,add_comm z]
    have hAdd := intervalIntegral.integral_comp_add_right (a := b) (b := x) K (Wn n)
    have hEq : (∫ z in b+Wn n..x+Wn n, K z)/W (Wn n) =
        ∫ z in b..x, G z*deriv (Fn n) z := by
      rw [← hAdd,← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro z _
      change K (z+Wn n)/W (Wn n) = G z*deriv (Fn n) z
      rw [he]
      simp only [G,Fn,deriv_div_const,deriv_comp_const_add]
      ring
    unfold w
    simp only [sub_zero,add_div,mul_div_assoc]
    rw [show (fun z => V (x+Wn n-z)*deriv W z) = K from rfl,hEq]
    simp only [Fn,add_comm x]
  have hMain (z : ℝ) : deriv F z = p*Real.exp (p*z) := by
    have hD := (((hasDerivAt_id z).const_mul p).exp).deriv
    simpa only [F,id_eq,mul_one,mul_comm] using hD
  have hH : h V δ b p x = F x+δ*(∫ z in b..x,G z*deriv F z) := by
    unfold h
    simp_rw [hMain,G]
    rw [show (fun z => V (x-z)*(p*Real.exp (p*z))) =
        (fun z => p*(Real.exp (p*z)*V (x-z))) from by funext z; ring,
      intervalIntegral.integral_const_mul]
    ring
  by_cases hbx : b ≤ x
  · have hF : AbsolutelyContinuousOnInterval F b x :=
      (by fun_prop : ContDiff ℝ 1 F).contDiffOn.absolutelyContinuousOnInterval
    have hG : AbsolutelyContinuousOnInterval G b x :=
      Bridges.reflectedAbsolutelyContinuous V b x x hbx
        (by simpa only [sub_self] using hVc hbx)
    have han (n : ℕ) : AbsolutelyContinuousOnInterval (fun z => W (Wn n+z)) b x := by
      have hf₀ : AbsolutelyContinuousOnInterval W (0-(-Wn n-b)) (0-(-Wn n-x)) := by
        convert hWc hbx n using 1 <;> ring
      have h1 := Bridges.reflectedAbsolutelyContinuous W (-Wn n-x) (-Wn n-b) 0
        (by linarith) hf₀
      have h2 := Bridges.reflectedAbsolutelyContinuous (fun s => W (0-s)) b x (-Wn n) hbx h1
      convert h2 using 2
      ring
    have hFn (n : ℕ) : AbsolutelyContinuousOnInterval (Fn n) b x := by
      simpa only [Fn,div_eq_inv_mul] using (han n).const_mul (W (Wn n))⁻¹
    have hGu : TendstoUniformlyOn (fun _ : ℕ => G) G atTop (uIcc b x) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall (fun _ z _ => by simpa only [dist_self] using hε)
    have hz := Bridges.uniformWeightedDerivativeLimit F G Fn (fun _ => G) b x hbx hF hG hFn
      (fun _ => hG.continuousOn) (fun n i j hij =>
        div_le_div_of_nonneg_right (hWmon (by linarith)) (hWpos n).le)
      (by simpa only [uIcc_of_le hbx] using hU) hGu
    rw [hH]
    exact ((hPt x).add (hz.const_mul δ)).congr (fun n => (hNum n).symm)
  · have hBx := le_of_not_ge hbx
    have hZero (g : ℝ → ℝ) : (∫ z in b..x,G z*g z) = 0 := by
      rw [intervalIntegral.integral_of_ge hBx]
      have hE : (∫ z in Ioc x b,G z*g z) = 0 := by
        calc
          _ = ∫ z in Ioc x b, (0 : ℝ) := setIntegral_congr_fun measurableSet_Ioc (fun z hz => by
            change V (x-z)*g z = 0
            rw [hV0 _ (sub_neg.mpr hz.1),zero_mul])
          _ = 0 := by simp
      rw [hE,neg_zero]
    rw [hH,hZero,mul_zero,add_zero]
    refine (hPt x).congr (fun n => ?_)
    rw [hNum,hZero,mul_zero,add_zero]
