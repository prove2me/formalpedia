-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.sharp_light_scalar_budget_through_320_outside_two_light_outside_activation_outside_activation_corners_055_outside_balanced_half
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T03:28:15.203145+00:00
-- url     : https://prove2.me/submissions/54d8404a-b888-4358-8030-5adfaacae373
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_1b.hex_60.Thm_HlawkaSchatten_DiagonalCutoff4_sharp_light_scalar_budget_through_320_outside_two_light_outside_activation_outside_activation_corners_055_outside_balanced_half_min_six_high_activation
import Theorems.hex_1d.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_sharp_light_scalar_budget_through_320_outside_two_light_outside_activation_outside_activation_corners_055_outside_balanced_half_outside_min_six_high_activation

open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

theorem solution :
    ∀ p : ℝ, Real.log 3/Real.log (3/2)≤p → p≤(16/5:ℝ) →
      ∀ w : Fin 4 → ℝ,
        (∀ i, 0≤w i) → (∑ i,w i)=1 → w 0<1/2 →
        (∀ i, i≠0 → w i≤(2*cyclicConstant p-1)^(1-p/(p-1))*w 0) →
        ¬(w 1=w 2 ∧ w 2=w 3) →
        let q := p/(p-1)
        let K := cyclicConstant p
        let cap := w 0*(1/K)^q+(1-w 0)*(2-1/K)^q
        cap < 2*(1-w 0) →
        (∀ i, cap < 1+2*w i) →
        ¬((11/4:ℝ)≤p ∧
          ((w 2+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 3≤1/20)) ∨
          (w 1+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 1+w 3≤1/20)) ∨
          (w 2+w 1≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 1≤1/20)))) →
        ¬(p<(11/4:ℝ) ∧
          (w 2+w 3≤1/100 ∨ w 1+w 3≤1/100 ∨ w 2+w 1≤1/100)) →
        ¬(p≤(11/4:ℝ) ∧
          ((w 2+w 3≤11/200 ∨ w 1+w 3≤11/200 ∨ w 2+w 1≤11/200) ∨
            ((197/400:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/25:ℝ)≤w i/(1-w 0)))) →
        ¬((p≤(11/4:ℝ) ∧ (239/500:ℝ)≤w 0 ∧
          (∀ i : Fin 4, i≠0 → (19/100:ℝ)≤w i/(1-w 0))) ∨
        ((11/4:ℝ)≤p ∧ (467/1000:ℝ)≤w 0 ∧
          ∀ i : Fin 4, i≠0 → (3/10:ℝ)≤w i/(1-w 0))) →
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by
  intro p hp hpU w hw mass hwHalf hLight unequal q K cap hCap hCapW old activation corners balanced
  by_cases cut : (p≤(11/4:ℝ) ∧ (47/100:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/50:ℝ)≤w i)
  · exact HlawkaSchatten.DiagonalCutoff4.sharp_light_scalar_budget_through_320_outside_two_light_outside_activation_outside_activation_corners_055_outside_balanced_half_min_six_high_activation
      p hp hpU w hw mass hwHalf hLight unequal hCap hCapW old activation corners balanced cut
  · exact HlawkaSchatten.DiagonalCutoff4.sharp_light_scalar_budget_through_320_outside_two_light_outside_activation_outside_activation_corners_055_outside_balanced_half_outside_min_six_high_activation
      p hp hpU w hw mass hwHalf hLight unequal hCap hCapW old activation corners balanced cut

#print axioms solution
