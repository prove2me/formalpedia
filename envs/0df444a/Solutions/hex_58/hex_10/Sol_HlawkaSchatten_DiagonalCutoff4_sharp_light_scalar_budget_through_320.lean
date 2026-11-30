-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.sharp_light_scalar_budget_through_320
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:27:31.122226+00:00
-- url     : https://prove2.me/submissions/bca1d77d-cf69-42b1-8eed-9b5da5da9078
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_6f.hex_ad.Thm_HlawkaSchatten_DiagonalCutoff4_sharp_light_scalar_budget_through_320_two_light
import Theorems.hex_7a.hex_76.Thm_HlawkaSchatten_DiagonalCutoff4_sharp_light_scalar_budget_through_320_outside_two_light


open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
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
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by
  intro p hp hpU w hw hsum hhalf hlight hUnequal q K cap hcap hcapw
  by_cases hCut : (11/4:ℝ)≤p ∧
          ((w 2+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 3≤1/20)) ∨
          (w 1+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 1+w 3≤1/20)) ∨
          (w 2+w 1≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 1≤1/20)))
  · exact HlawkaSchatten.DiagonalCutoff4.sharp_light_scalar_budget_through_320_two_light p hp hpU w hw hsum hhalf hlight hUnequal hcap hcapw hCut
  · exact HlawkaSchatten.DiagonalCutoff4.sharp_light_scalar_budget_through_320_outside_two_light p hp hpU w hw hsum hhalf hlight hUnequal hcap hcapw hCut

#print axioms solution
