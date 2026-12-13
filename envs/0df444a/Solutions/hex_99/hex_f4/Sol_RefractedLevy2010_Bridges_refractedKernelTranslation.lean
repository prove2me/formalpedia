-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedKernelTranslation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:21:26.00971+00:00
-- url     : https://prove2.me/submissions/97033aaf-2818-495f-99a0-ecbf4cafb981

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory RefractedLevy2010

theorem solution (W V : ℝ → ℝ) (δ b x y c : ℝ) :
    w W V δ (b+c) (x+c) (y+c) = w W V δ b x y ∧
      kernel W V δ (b+c) (x+c) (y+c) = kernel W V δ b x y := by
  have hW : w W V δ (b+c) (x+c) (y+c) = w W V δ b x y := by
    let G (s : ℝ) := V (x+c-s)*deriv W (s-(y+c))
    have hG : (fun s => G (s+c)) = fun z => V (x-z)*deriv W (z-y) := by
      funext z
      dsimp [G]
      rw [show x+c-(z+c)=x-z from by ring,show z+c-(y+c)=z-y from by ring]
    have hI := intervalIntegral.integral_comp_add_right (a := b) (b := x) G c
    unfold w
    rw [show x+c-(y+c)=x-y from by ring,← hI,hG]
  exact ⟨hW,by
    unfold kernel
    simp only [add_le_add_iff_right,show x+c-(y+c)=x-y from by ring,hW]⟩
