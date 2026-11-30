-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff21.localized_domain4_21_29
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-10-17T14:44:29.552861+00:00
-- url     : https://prove2.me/submissions/11b73bef-8009-4b18-97b2-9fb2ac1d75da

import Theorems.hex_31.hex_2d.Thm_HlawkaSchatten_DiagonalCutoff21_localized_domain2_21_29_part0
import Theorems.hex_0a.hex_6a.Thm_HlawkaSchatten_DiagonalCutoff21_localized_domain2_21_29_part1
import Mathlib.Tactic.Linarith
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, (393/16 : ℝ) ≤ p → p ≤ (395/16 : ℝ) → ∀ X : Fin 3 → Fin 3 → ℝ,
      (∀ i, -(607/500 : ℝ) ≤ X i i ∧ X i i ≤ -(189/500 : ℝ)) →
      (∀ j i, j ≠ i → (349/500 : ℝ) ≤ X j i ∧ X j i ≤ (607/500 : ℝ)) →
      lpNorm p (X 0) + lpNorm p (X 1) + lpNorm p (X 2) = 3 →
      lpNorm p (X 0 + X 1 + X 2) < (3033/2500 : ℝ) →
      pairGapSum (lpNorm p) (X 0) (X 1) (X 2) < 2 / ((273/625 : ℝ)*p) →
      (∀ j, -(2239/2000 : ℝ) ≤ X j j ∧ X j j ≤ -(4577/10000 : ℝ)) ∧
      (∀ j i, j ≠ i → (3863/5000 : ℝ) ≤ X j i ∧ X j i ≤ (1483/1250 : ℝ)) ∧
      (∀ j, lpNorm p (X j) ≤ (149298789/125000000 : ℝ)) ∧
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → (82967765642843/51460500000000 : ℝ) ≤ X j i + X k i) ∧
      (59752599691237/10292100000000 : ℝ) ≤ X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1 := by
  intro p hp hpmax X hd ho hS hT hG
  rcases le_total p (197/8 : ℝ) with hl | hr
  ·
    exact HlawkaSchatten.DiagonalCutoff21.localized_domain2_21_29_part0 p (by linarith) (by linarith) X hd ho hS hT hG
  ·
    exact HlawkaSchatten.DiagonalCutoff21.localized_domain2_21_29_part1 p (by linarith) (by linarith) X hd ho hS hT hG

#print axioms solution
