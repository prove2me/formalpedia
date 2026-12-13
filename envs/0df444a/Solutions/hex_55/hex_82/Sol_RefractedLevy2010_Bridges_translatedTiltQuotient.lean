-- Prove2me | solution 1 for RefractedLevy2010.Bridges.translatedTiltQuotient
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:21:26.01256+00:00
-- url     : https://prove2.me/submissions/fe8b9efb-f6cb-42f7-b6f0-80f8c9621b4e

import Mathlib
import Theorems.hex_8b.hex_8d.Thm_RefractedLevy2010_Bridges_tiltedScaleRatios
import Theorems.hex_70.hex_d8.Thm_RefractedLevy2010_Bridges_spatialMonotoneScaleLocalUniform

open Set Filter
open scoped Topology
noncomputable section

theorem solution (W : ℝ → ℝ) (p L : ℝ) (hL : 0 < L)
    (hWmon : Monotone W)
    (hLim : Tendsto (fun x : ℝ => Real.exp (-p*x)*W x) atTop (𝓝 L))
    (hMon : Monotone (fun x : ℝ => Real.exp (-p*x)*W x))
    (hMax : ∀ x, Real.exp (-p*x)*W x ≤ L)
    (an : ℕ → ℝ) (hAn : Tendsto an atTop atTop) (hPos : ∀ n, 0 < W (an n)) :
    (∀ z, Tendsto (fun n => W (an n+z)/W (an n)) atTop (𝓝 (Real.exp (p*z)))) ∧
    (∀ l u : ℝ, TendstoUniformlyOn (fun n z => W (an n+z)/W (an n))
      (fun z => Real.exp (p*z)) atTop (Icc l u)) ∧
    ∀ᶠ n in atTop, ∀ z : ℝ, W (an n+z)/W (an n) ≤ 2*Real.exp (p*z) := by
  obtain ⟨hRatio,_⟩ := RefractedLevy2010.Bridges.tiltedScaleRatios W p L hL hLim hMon
  have hPt (z : ℝ) : Tendsto (fun n => W (an n+z)/W (an n)) atTop (𝓝 (Real.exp (p*z))) := by
    simpa only [Function.comp_def,sub_neg_eq_add,mul_neg,neg_mul,neg_neg] using (hRatio (-z)).comp hAn
  refine ⟨hPt,?_,?_⟩
  · intro l u
    by_cases hlu : l ≤ u
    · let F (n : ℕ) (x : ℝ) := W (an n+(l+x))/W (an n)
      let G (x : ℝ) := Real.exp (p*(l+x))
      have hFm (n : ℕ) : MonotoneOn (F n) (Ici 0) :=
        fun i _ j _ hij => div_le_div_of_nonneg_right (hWmon (by linarith)) (hPos n).le
      have hu := RefractedLevy2010.Bridges.spatialMonotoneScaleLocalUniform F G
        (by unfold G; fun_prop) hFm (fun x _ => hPt (l+x)) (Icc 0 (u-l))
        (fun _ hy => hy.1) isCompact_Icc
      have hm : TendstoUniformlyOn (fun n z => F n (z-l)) (fun z => G (z-l)) atTop (Icc l u) :=
        (hu.comp (fun z : ℝ => z-l)).mono (fun z hz => ⟨sub_nonneg.mpr hz.1,sub_le_sub_right hz.2 l⟩)
      have hs (z : ℝ) : l+(z-l)=z := by ring
      simpa only [F,G,hs] using hm
    · rw [Icc_eq_empty_of_lt (lt_of_not_ge hlu)]
      exact tendstoUniformlyOn_empty
  · filter_upwards [(tendsto_order.mp (hLim.comp hAn)).1 (L/2) (by linarith)] with n hn
    change L/2 < Real.exp (-p*an n)*W (an n) at hn
    intro z
    have hD (x : ℝ) : Real.exp (-p*x)*W x = Real.exp (-(p*x))*W x := by rw [neg_mul]
    have hE : W (an n+z)/W (an n) = Real.exp (p*z) *
        ((Real.exp (-p*(an n+z))*W (an n+z))/(Real.exp (-p*an n)*W (an n))) := by
      rw [← mul_div_assoc,← mul_assoc,← Real.exp_add,
        show p*z + -p*(an n+z) = -p*an n from by ring, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    rw [hE]
    have hp0 : 0 < Real.exp (-p*an n)*W (an n) := mul_pos (Real.exp_pos _) (hPos n)
    have hDiv : (Real.exp (-p*(an n+z))*W (an n+z))/(Real.exp (-p*an n)*W (an n)) ≤ 2 :=
      (div_le_iff₀ hp0).2 ((hMax _).trans (by linarith))
    exact (mul_le_mul_of_nonneg_left hDiv (Real.exp_pos _).le).trans_eq (mul_comm _ _)
