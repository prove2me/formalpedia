-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.sharp_light_budget_outside_light_ratios_wider_head_and_lower_exponent
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-16T10:26:49.355065+00:00
-- url     : https://prove2.me/submissions/2c3533f1-ce81-4780-a66c-a6f15b266b2c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Theorems.hex_d1.hex_05.Thm_HlawkaSchatten_DiagonalCutoff4_dnf_short_regions_of_light_budget
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction


set_option maxHeartbeats 0

-- Shared excluded-region predicates (hoisted to keep the file small).
private abbrev p2me_R1 (p : ℝ) (w : Fin 4 → ℝ) : Prop :=
  (11/4:ℝ)≤p ∧ ((w 2+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 3≤1/20)) ∨ (w 1+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 1+w 3≤1/20)) ∨ (w 2+w 1≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 1≤1/20)))

private abbrev p2me_R2 (p : ℝ) (w : Fin 4 → ℝ) : Prop :=
  p<(11/4:ℝ) ∧ (w 2+w 3≤1/100 ∨ w 1+w 3≤1/100 ∨ w 2+w 1≤1/100)

private abbrev p2me_R3 (p : ℝ) (w : Fin 4 → ℝ) : Prop :=
  p≤(11/4:ℝ) ∧ ((w 2+w 3≤11/200 ∨ w 1+w 3≤11/200 ∨ w 2+w 1≤11/200) ∨ ((197/400:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/25:ℝ)≤w i/(1-w 0)))

private abbrev p2me_R4 (p : ℝ) (w : Fin 4 → ℝ) : Prop :=
  (p≤(11/4:ℝ) ∧ (239/500:ℝ)≤w 0 ∧ (∀ i : Fin 4, i≠0 → (19/100:ℝ)≤w i/(1-w 0))) ∨ ((11/4:ℝ)≤p ∧ (467/1000:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/10:ℝ)≤w i/(1-w 0))

private abbrev p2me_R5 (p : ℝ) (w : Fin 4 → ℝ) : Prop :=
  p≤(11/4:ℝ) ∧ (47/100:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/50:ℝ)≤w i

private abbrev p2me_R6 (p : ℝ) (w : Fin 4 → ℝ) : Prop :=
  p≤(11/4:ℝ) ∧ ((w 2+w 3≤17/250 ∨ w 1+w 3≤17/250 ∨ w 2+w 1≤17/250) ∨ (w 0≤47/100 ∧ (((w 2+w 3≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 3) ∨ (w 2+w 3≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 3)) ∨ ((w 1+w 3≤2/25 ∧ (1/50:ℝ)≤w 1 ∧ (1/50:ℝ)≤w 3) ∨ (w 1+w 3≤16/125 ∧ (1/25:ℝ)≤w 1 ∧ (1/25:ℝ)≤w 3)) ∨ ((w 2+w 1≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 1) ∨ (w 2+w 1≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 1)))))

private abbrev p2me_R7 (p : ℝ) (w : Fin 4 → ℝ) : Prop :=
  w 0≤47/100 ∧ (((11/4:ℝ)≤p ∧ (w 2+w 3≤13/100 ∨ w 1+w 3≤13/100 ∨ w 2+w 1≤13/100)) ∨ ((68/25:ℝ)≤p ∧ p≤11/4 ∧ (w 2+w 3≤21/200 ∨ w 1+w 3≤21/200 ∨ w 2+w 1≤21/200)))

private abbrev p2me_R8 (p : ℝ) (w : Fin 4 → ℝ) : Prop :=
  ((14/5:ℝ)≤p ∧ w 0≤49/100 ∧ (w 2+w 3≤59/500 ∨ w 1+w 3≤59/500 ∨ w 2+w 1≤59/500)) ∨ ((1357/500:ℝ)≤p ∧ p≤68/25 ∧ w 0≤47/100 ∧ (w 2+w 3≤93/1000 ∨ w 1+w 3≤93/1000 ∨ w 2+w 1≤93/1000))

private theorem p2me_clause_1 (p : ℝ) (w : Fin 4 → ℝ)
    (h : ((11/4:ℝ)≤p ∧ (w 2+w 3)≤(1/25:ℝ))) :
    p2me_R1 p w := by
  unfold p2me_R1
  tauto

private theorem p2me_clause_2 (p : ℝ) (w : Fin 4 → ℝ)
    (h : ((11/4:ℝ)≤p ∧ (14/5:ℝ)≤p ∧ (w 2+w 3)≤(1/20:ℝ))) :
    p2me_R1 p w := by
  unfold p2me_R1
  tauto

private theorem p2me_clause_3 (p : ℝ) (w : Fin 4 → ℝ)
    (h : ((11/4:ℝ)≤p ∧ (w 1+w 3)≤(1/25:ℝ))) :
    p2me_R1 p w := by
  unfold p2me_R1
  tauto

private theorem p2me_clause_4 (p : ℝ) (w : Fin 4 → ℝ)
    (h : ((11/4:ℝ)≤p ∧ (14/5:ℝ)≤p ∧ (w 1+w 3)≤(1/20:ℝ))) :
    p2me_R1 p w := by
  unfold p2me_R1
  tauto

private theorem p2me_clause_5 (p : ℝ) (w : Fin 4 → ℝ)
    (h : ((11/4:ℝ)≤p ∧ (w 2+w 1)≤(1/25:ℝ))) :
    p2me_R1 p w := by
  unfold p2me_R1
  tauto

private theorem p2me_clause_6 (p : ℝ) (w : Fin 4 → ℝ)
    (h : ((11/4:ℝ)≤p ∧ (14/5:ℝ)≤p ∧ (w 2+w 1)≤(1/20:ℝ))) :
    p2me_R1 p w := by
  unfold p2me_R1
  tauto

private theorem p2me_clause_7 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p<(11/4:ℝ) ∧ (w 2+w 3)≤(1/100:ℝ))) :
    p2me_R2 p w := by
  unfold p2me_R2
  tauto

private theorem p2me_clause_8 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p<(11/4:ℝ) ∧ (w 1+w 3)≤(1/100:ℝ))) :
    p2me_R2 p w := by
  unfold p2me_R2
  tauto

private theorem p2me_clause_9 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p<(11/4:ℝ) ∧ (w 2+w 1)≤(1/100:ℝ))) :
    p2me_R2 p w := by
  unfold p2me_R2
  tauto

private theorem p2me_clause_10 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ (w 2+w 3)≤(11/200:ℝ))) :
    p2me_R3 p w := by
  unfold p2me_R3
  tauto

private theorem p2me_clause_11 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ (w 1+w 3)≤(11/200:ℝ))) :
    p2me_R3 p w := by
  unfold p2me_R3
  tauto

private theorem p2me_clause_12 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ (w 2+w 1)≤(11/200:ℝ))) :
    p2me_R3 p w := by
  unfold p2me_R3
  tauto

private theorem p2me_clause_13 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ (197/400:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/25:ℝ)≤w i/(1-w 0))) :
    p2me_R3 p w := by
  unfold p2me_R3
  tauto

private theorem p2me_clause_14 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ (239/500:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (19/100:ℝ)≤w i/(1-w 0))) :
    p2me_R4 p w := by
  unfold p2me_R4
  tauto

private theorem p2me_clause_15 (p : ℝ) (w : Fin 4 → ℝ)
    (h : ((11/4:ℝ)≤p ∧ (467/1000:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/10:ℝ)≤w i/(1-w 0))) :
    p2me_R4 p w := by
  unfold p2me_R4
  tauto

private theorem p2me_clause_16 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ (47/100:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/50:ℝ)≤w i)) :
    p2me_R5 p w := by
  unfold p2me_R5
  tauto

private theorem p2me_clause_17 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ (w 2+w 3)≤(17/250:ℝ))) :
    p2me_R6 p w := by
  unfold p2me_R6
  tauto

private theorem p2me_clause_18 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ (w 1+w 3)≤(17/250:ℝ))) :
    p2me_R6 p w := by
  unfold p2me_R6
  tauto

private theorem p2me_clause_19 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ (w 2+w 1)≤(17/250:ℝ))) :
    p2me_R6 p w := by
  unfold p2me_R6
  tauto

private theorem p2me_clause_20 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 2+w 3)≤(2/25:ℝ) ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 3)) :
    p2me_R6 p w := by
  unfold p2me_R6
  tauto

private theorem p2me_clause_21 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 2+w 3)≤(16/125:ℝ) ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 3)) :
    p2me_R6 p w := by
  unfold p2me_R6
  tauto

private theorem p2me_clause_22 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 1+w 3)≤(2/25:ℝ) ∧ (1/50:ℝ)≤w 1 ∧ (1/50:ℝ)≤w 3)) :
    p2me_R6 p w := by
  unfold p2me_R6
  tauto

private theorem p2me_clause_23 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 1+w 3)≤(16/125:ℝ) ∧ (1/25:ℝ)≤w 1 ∧ (1/25:ℝ)≤w 3)) :
    p2me_R6 p w := by
  unfold p2me_R6
  tauto

private theorem p2me_clause_24 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 2+w 1)≤(2/25:ℝ) ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 1)) :
    p2me_R6 p w := by
  unfold p2me_R6
  tauto

private theorem p2me_clause_25 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (p≤(11/4:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 2+w 1)≤(16/125:ℝ) ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 1)) :
    p2me_R6 p w := by
  unfold p2me_R6
  tauto

private theorem p2me_clause_26 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (w 0≤(47/100:ℝ) ∧ (11/4:ℝ)≤p ∧ (w 2+w 3)≤(13/100:ℝ))) :
    p2me_R7 p w := by
  unfold p2me_R7
  tauto

private theorem p2me_clause_27 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (w 0≤(47/100:ℝ) ∧ (11/4:ℝ)≤p ∧ (w 1+w 3)≤(13/100:ℝ))) :
    p2me_R7 p w := by
  unfold p2me_R7
  tauto

private theorem p2me_clause_28 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (w 0≤(47/100:ℝ) ∧ (11/4:ℝ)≤p ∧ (w 2+w 1)≤(13/100:ℝ))) :
    p2me_R7 p w := by
  unfold p2me_R7
  tauto

private theorem p2me_clause_29 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (w 0≤(47/100:ℝ) ∧ (68/25:ℝ)≤p ∧ p≤(11/4:ℝ) ∧ (w 2+w 3)≤(21/200:ℝ))) :
    p2me_R7 p w := by
  unfold p2me_R7
  tauto

private theorem p2me_clause_30 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (w 0≤(47/100:ℝ) ∧ (68/25:ℝ)≤p ∧ p≤(11/4:ℝ) ∧ (w 1+w 3)≤(21/200:ℝ))) :
    p2me_R7 p w := by
  unfold p2me_R7
  tauto

private theorem p2me_clause_31 (p : ℝ) (w : Fin 4 → ℝ)
    (h : (w 0≤(47/100:ℝ) ∧ (68/25:ℝ)≤p ∧ p≤(11/4:ℝ) ∧ (w 2+w 1)≤(21/200:ℝ))) :
    p2me_R7 p w := by
  unfold p2me_R7
  tauto

private theorem p2me_clause_32 (p : ℝ) (w : Fin 4 → ℝ)
    (h : ((14/5:ℝ)≤p ∧ w 0≤(49/100:ℝ) ∧ (w 2+w 3)≤(59/500:ℝ))) :
    p2me_R8 p w := by
  unfold p2me_R8
  tauto

private theorem p2me_clause_33 (p : ℝ) (w : Fin 4 → ℝ)
    (h : ((14/5:ℝ)≤p ∧ w 0≤(49/100:ℝ) ∧ (w 1+w 3)≤(59/500:ℝ))) :
    p2me_R8 p w := by
  unfold p2me_R8
  tauto

private theorem p2me_clause_34 (p : ℝ) (w : Fin 4 → ℝ)
    (h : ((14/5:ℝ)≤p ∧ w 0≤(49/100:ℝ) ∧ (w 2+w 1)≤(59/500:ℝ))) :
    p2me_R8 p w := by
  unfold p2me_R8
  tauto

private theorem p2me_clause_35 (p : ℝ) (w : Fin 4 → ℝ)
    (h : ((1357/500:ℝ)≤p ∧ p≤(68/25:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 2+w 3)≤(93/1000:ℝ))) :
    p2me_R8 p w := by
  unfold p2me_R8
  tauto

private theorem p2me_clause_36 (p : ℝ) (w : Fin 4 → ℝ)
    (h : ((1357/500:ℝ)≤p ∧ p≤(68/25:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 1+w 3)≤(93/1000:ℝ))) :
    p2me_R8 p w := by
  unfold p2me_R8
  tauto

private theorem p2me_clause_37 (p : ℝ) (w : Fin 4 → ℝ)
    (h : ((1357/500:ℝ)≤p ∧ p≤(68/25:ℝ) ∧ w 0≤(47/100:ℝ) ∧ (w 2+w 1)≤(93/1000:ℝ))) :
    p2me_R8 p w := by
  unfold p2me_R8
  tauto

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
  intro p hp hpU w hw mass half hLight unequal q K cap hCap hCapW hR1 hR2 hR3 hR4 hR5 hR6 hR7 hR8
  exact HlawkaSchatten.DiagonalCutoff4.dnf_short_regions_of_light_budget p hp hpU w hw mass half hLight unequal hCap hCapW
    (by intro hD; exact hR1 (p2me_clause_1 p w hD))
    (by intro hD; exact hR1 (p2me_clause_2 p w hD))
    (by intro hD; exact hR1 (p2me_clause_3 p w hD))
    (by intro hD; exact hR1 (p2me_clause_4 p w hD))
    (by intro hD; exact hR1 (p2me_clause_5 p w hD))
    (by intro hD; exact hR1 (p2me_clause_6 p w hD))
    (by intro hD; exact hR2 (p2me_clause_7 p w hD))
    (by intro hD; exact hR2 (p2me_clause_8 p w hD))
    (by intro hD; exact hR2 (p2me_clause_9 p w hD))
    (by intro hD; exact hR3 (p2me_clause_10 p w hD))
    (by intro hD; exact hR3 (p2me_clause_11 p w hD))
    (by intro hD; exact hR3 (p2me_clause_12 p w hD))
    (by intro hD; exact hR3 (p2me_clause_13 p w hD))
    (by intro hD; exact hR4 (p2me_clause_14 p w hD))
    (by intro hD; exact hR4 (p2me_clause_15 p w hD))
    (by intro hD; exact hR5 (p2me_clause_16 p w hD))
    (by intro hD; exact hR6 (p2me_clause_17 p w hD))
    (by intro hD; exact hR6 (p2me_clause_18 p w hD))
    (by intro hD; exact hR6 (p2me_clause_19 p w hD))
    (by intro hD; exact hR6 (p2me_clause_20 p w hD))
    (by intro hD; exact hR6 (p2me_clause_21 p w hD))
    (by intro hD; exact hR6 (p2me_clause_22 p w hD))
    (by intro hD; exact hR6 (p2me_clause_23 p w hD))
    (by intro hD; exact hR6 (p2me_clause_24 p w hD))
    (by intro hD; exact hR6 (p2me_clause_25 p w hD))
    (by intro hD; exact hR7 (p2me_clause_26 p w hD))
    (by intro hD; exact hR7 (p2me_clause_27 p w hD))
    (by intro hD; exact hR7 (p2me_clause_28 p w hD))
    (by intro hD; exact hR7 (p2me_clause_29 p w hD))
    (by intro hD; exact hR7 (p2me_clause_30 p w hD))
    (by intro hD; exact hR7 (p2me_clause_31 p w hD))
    (by intro hD; exact hR8 (p2me_clause_32 p w hD))
    (by intro hD; exact hR8 (p2me_clause_33 p w hD))
    (by intro hD; exact hR8 (p2me_clause_34 p w hD))
    (by intro hD; exact hR8 (p2me_clause_35 p w hD))
    (by intro hD; exact hR8 (p2me_clause_36 p w hD))
    (by intro hD; exact hR8 (p2me_clause_37 p w hD))
