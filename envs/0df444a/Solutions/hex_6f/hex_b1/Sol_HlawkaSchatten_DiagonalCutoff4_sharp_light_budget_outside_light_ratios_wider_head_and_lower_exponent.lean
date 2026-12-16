-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.sharp_light_budget_outside_light_ratios_wider_head_and_lower_exponent
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-16T13:58:43.391708+00:00
-- url     : https://prove2.me/submissions/8b9d6ef9-0646-40f8-951d-c8bf53d00187
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Data.Fin.VecNotation

import Theorems.hex_fe.hex_d7.Thm_HlawkaSchatten_DiagonalCutoff4_short_open_p_lt_1357_of_light_budget
import Theorems.hex_4e.hex_85.Thm_HlawkaSchatten_DiagonalCutoff4_short_open_1357_le_p_le_68_of_light_budget
import Theorems.hex_70.hex_82.Thm_HlawkaSchatten_DiagonalCutoff4_short_open_68_lt_p_lt_11_of_light_budget
import Theorems.hex_31.hex_fe.Thm_HlawkaSchatten_DiagonalCutoff4_short_open_p_eq_11_4_of_light_budget
import Theorems.hex_9b.hex_e7.Thm_HlawkaSchatten_DiagonalCutoff4_short_open_11_4_lt_p_lt_14_5_of_light_budget
import Theorems.hex_b4.hex_d7.Thm_HlawkaSchatten_DiagonalCutoff4_short_open_14_5_le_p_of_light_budget

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

set_option maxHeartbeats 0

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
        ¬(p≤(11/4:ℝ) ∧ (47/100:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/50:ℝ)≤w i) →
        ¬(p≤(11/4:ℝ) ∧ ((w 2+w 3≤17/250 ∨ w 1+w 3≤17/250 ∨ w 2+w 1≤17/250) ∨
            (w 0≤47/100 ∧ (((w 2+w 3≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 3) ∨
                  (w 2+w 3≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 3)) ∨
                ((w 1+w 3≤2/25 ∧ (1/50:ℝ)≤w 1 ∧ (1/50:ℝ)≤w 3) ∨
                  (w 1+w 3≤16/125 ∧ (1/25:ℝ)≤w 1 ∧ (1/25:ℝ)≤w 3)) ∨
                ((w 2+w 1≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 1) ∨
                  (w 2+w 1≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 1)))))) →
        ¬(w 0≤47/100 ∧
          (((11/4:ℝ)≤p ∧ (w 2+w 3≤13/100 ∨ w 1+w 3≤13/100 ∨ w 2+w 1≤13/100)) ∨
           ((68/25:ℝ)≤p ∧ p≤11/4 ∧ (w 2+w 3≤21/200 ∨ w 1+w 3≤21/200 ∨ w 2+w 1≤21/200)))) →
        ¬(((14/5:ℝ)≤p ∧ w 0≤49/100 ∧
          (w 2+w 3≤59/500 ∨ w 1+w 3≤59/500 ∨ w 2+w 1≤59/500)) ∨
         ((1357/500:ℝ)≤p ∧ p≤68/25 ∧ w 0≤47/100 ∧
          (w 2+w 3≤93/1000 ∨ w 1+w 3≤93/1000 ∨ w 2+w 1≤93/1000))) →
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by
  intro p hp hpU w hw mass half hLight unequal q K cap hCap hCapW
    hR1 hR2 hR3 hR4 hR5 hR6 hR7 hR8
  by_cases hlt1357 : p < (1357/500:ℝ)
  · exact HlawkaSchatten.DiagonalCutoff4.short_open_p_lt_1357_of_light_budget
      p hp hpU w hw mass half hLight unequal hCap hCapW hlt1357
      hR2 hR3 hR4 hR5 hR6
  · by_cases hle68 : p ≤ (68/25:ℝ)
    · exact HlawkaSchatten.DiagonalCutoff4.short_open_1357_le_p_le_68_of_light_budget
        p hp hpU w hw mass half hLight unequal hCap hCapW
        ⟨le_of_not_gt hlt1357, hle68⟩ hR2 hR3 hR4 hR5 hR6 hR7 hR8
    · have hgt68 : (68/25:ℝ) < p := lt_of_not_ge hle68
      by_cases hlt11 : p < (11/4:ℝ)
      · exact HlawkaSchatten.DiagonalCutoff4.short_open_68_lt_p_lt_11_of_light_budget
          p hp hpU w hw mass half hLight unequal hCap hCapW
          ⟨hgt68, hlt11⟩ hR2 hR3 hR4 hR5 hR6 hR7
      · have hge11 : (11/4:ℝ) ≤ p := le_of_not_gt hlt11
        by_cases heq11 : p = (11/4:ℝ)
        · exact HlawkaSchatten.DiagonalCutoff4.short_open_p_eq_11_4_of_light_budget
            p hp hpU w hw mass half hLight unequal hCap hCapW heq11
            hR1 hR3 hR4 hR5 hR6 hR7
        · have hgt11 : (11/4:ℝ) < p := lt_of_le_of_ne hge11 (fun h => heq11 h.symm)
          by_cases hlt14 : p < (14/5:ℝ)
          · exact HlawkaSchatten.DiagonalCutoff4.short_open_11_4_lt_p_lt_14_5_of_light_budget
              p hp hpU w hw mass half hLight unequal hCap hCapW
              ⟨hgt11, hlt14⟩ hR1 hR4 hR7
          · have hge14 : (14/5:ℝ) ≤ p := le_of_not_gt hlt14
            exact HlawkaSchatten.DiagonalCutoff4.short_open_14_5_le_p_of_light_budget
              p hp hpU w hw mass half hLight unequal hCap hCapW hge14
              hR1 hR4 hR7 hR8
