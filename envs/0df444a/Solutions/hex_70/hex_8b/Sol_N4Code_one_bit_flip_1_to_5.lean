-- Prove2me | solution 1 for N4Code.one_bit_flip_1_to_5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:50.713816+00:00
-- url     : https://prove2.me/submissions/6bab9164-a2da-4e9f-bfae-0c0f7a2c870f

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_81.hex_56.Thm_N4Code_one_bit_flip_better
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv
import Theorems.hex_78.hex_d0.Thm_N4Code_row_rowPermutedCode
import Theorems.hex_8e.hex_24.Thm_N4Code_universalBetter_of_equivalent
import Theorems.hex_fa.hex_78.Thm_N4Code_rho15_col1
import Theorems.hex_bc.hex_75.Thm_N4Code_rho15_col5

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col1) (hcol' : C' t = col5)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (heven : Even (hammingDist (row1 C) (row3 C))) :
    UniversalBetter C' C := by
  let Cρ : Code n := rowPermutedCode rho15 C
  let C'ρ : Code n := rowPermutedCode rho15 C'
  have hcolρ : Cρ t = col1 := by
    unfold Cρ rowPermutedCode
    rw [hcol]
    exact rho15_col1
  have hcol'ρ : C'ρ t = col3 := by
    unfold C'ρ rowPermutedCode
    rw [hcol']
    exact rho15_col5
  have hsameρ : ∀ u : Fin n, u ≠ t → C'ρ u = Cρ u := by
    intro u hu
    unfold C'ρ Cρ rowPermutedCode
    rw [hsame u hu]
  have hC'ρ : C'ρ = replaceColumn Cρ t col3 := by
    funext u
    by_cases hu : u = t
    · subst u
      simp [C'ρ, Cρ, rowPermutedCode, replaceColumn, hcol', rho15_col5]
    · have hsu : C' u = C u := hsame u hu
      simp [C'ρ, Cρ, rowPermutedCode, replaceColumn, hu, hsu]
  have hevenρ : Even (hammingDist (row2 Cρ) (row3 Cρ)) := by
    change Even (hammingDist (row (rowPermutedCode rho15 C) 2) (row (rowPermutedCode rho15 C) 3))
    rw [row_rowPermutedCode rho15 C 2, row_rowPermutedCode rho15 C 3]
    rw [show rho15 2 = (1 : Fin 4) by decide, show rho15 3 = (3 : Fin 4) by decide]
    exact heven
  have hbetter : UniversalBetter C'ρ Cρ := by
    have h := one_bit_flip_better Cρ (replaceColumn Cρ t col3) t hcolρ (by simp [replaceColumn]) (by
      intro u hu
      simp [replaceColumn, hu]) hevenρ
    simpa [hC'ρ] using h
  exact universalBetter_of_equivalent C' C'ρ C Cρ
    (rowPermutedCode_equiv rho15 C') (rowPermutedCode_equiv rho15 C) hbetter
end N4Code
