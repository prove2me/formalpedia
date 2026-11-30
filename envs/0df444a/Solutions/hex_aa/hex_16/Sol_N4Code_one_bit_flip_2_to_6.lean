-- Prove2me | solution 1 for N4Code.one_bit_flip_2_to_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:52.627399+00:00
-- url     : https://prove2.me/submissions/0648afee-da6d-40a2-bfc6-9886b6ba4c44

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_81.hex_56.Thm_N4Code_one_bit_flip_better
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv
import Theorems.hex_78.hex_d0.Thm_N4Code_row_rowPermutedCode
import Theorems.hex_8e.hex_24.Thm_N4Code_universalBetter_of_equivalent
import Theorems.hex_73.hex_97.Thm_N4Code_rho26_col2
import Theorems.hex_50.hex_ac.Thm_N4Code_rho26_col6

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = colOfNat 2) (hcol' : C' t = col6)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (heven : Even (hammingDist (row1 C) (row2 C))) :
    UniversalBetter C' C := by
  let Cρ : Code n := rowPermutedCode rho26 C
  let C'ρ : Code n := rowPermutedCode rho26 C'
  have hcolρ : Cρ t = col1 := by
    unfold Cρ rowPermutedCode
    rw [hcol]
    exact rho26_col2
  have hcol'ρ : C'ρ t = col3 := by
    unfold C'ρ rowPermutedCode
    rw [hcol']
    exact rho26_col6
  have hsameρ : ∀ u : Fin n, u ≠ t → C'ρ u = Cρ u := by
    intro u hu
    unfold C'ρ Cρ rowPermutedCode
    rw [hsame u hu]
  have hC'ρ : C'ρ = replaceColumn Cρ t col3 := by
    funext u
    by_cases hu : u = t
    · subst u
      simp [C'ρ, Cρ, rowPermutedCode, replaceColumn, hcol', rho26_col6]
    · have hsu : C' u = C u := hsame u hu
      simp [C'ρ, Cρ, rowPermutedCode, replaceColumn, hu, hsu]
  have hevenρ : Even (hammingDist (row2 Cρ) (row3 Cρ)) := by
    change Even (hammingDist (row (rowPermutedCode rho26 C) 2) (row (rowPermutedCode rho26 C) 3))
    rw [row_rowPermutedCode rho26 C 2, row_rowPermutedCode rho26 C 3]
    rw [show rho26 2 = (1 : Fin 4) by decide, show rho26 3 = (2 : Fin 4) by decide]
    exact heven
  have hbetter : UniversalBetter C'ρ Cρ := by
    have h := one_bit_flip_better Cρ (replaceColumn Cρ t col3) t hcolρ (by simp [replaceColumn]) (by
      intro u hu
      simp [replaceColumn, hu]) hevenρ
    simpa [hC'ρ] using h
  exact universalBetter_of_equivalent C' C'ρ C Cρ
    (rowPermutedCode_equiv rho26 C') (rowPermutedCode_equiv rho26 C) hbetter
end N4Code
