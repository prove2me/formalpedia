-- Prove2me | solution 1 for N4Code.interchange_step_13
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:17.397142+00:00
-- url     : https://prove2.me/submissions/23cc17f8-4b14-4fff-b8a1-13e8410181b9

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv
import Theorems.hex_5d.hex_a7.Thm_N4Code_step_12
import Theorems.hex_7f.hex_fe.Thm_N4Code_universalBetter_of_equal_left
import Theorems.hex_ec.hex_c2.Thm_N4Code_universalBetter_of_equal_right
import Theorems.hex_79.hex_1a.Thm_N4Code_count_rho13_1
import Theorems.hex_4e.hex_2c.Thm_N4Code_count_rho13_2
import Theorems.hex_6d.hex_2e.Thm_N4Code_count_rho13_4
import Theorems.hex_4e.hex_d7.Thm_N4Code_totalCounts_rowPermutedCode_rho13
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n)
    (h2 : 0 < count C 2) (h4 : 0 < count C 4) :
    ∃ C' : Code n, UniversalBetter C' C ∧ totalCounts C' {1,2,3,4,5,6} = n ∧
      count C' 1 + count C' 2 + count C' 4 < count C 1 + count C 2 + count C 4 := by
  let D := rowPermutedCode rho13 C
  have htotD : totalCounts D {1,2,3,4,5,6} = n := totalCounts_rowPermutedCode_rho13 C h
  have h1D : 0 < count D 1 := by rw [count_rho13_1 C h]; exact h4
  have h2D : 0 < count D 2 := by rw [count_rho13_2 C h]; exact h2
  rcases step_12 D htotD h1D h2D with ⟨D₂, hbD, htD, hmD⟩
  let E := rowPermutedCode rho13 D₂
  have htotE : totalCounts E {1,2,3,4,5,6} = n := totalCounts_rowPermutedCode_rho13 D₂ htD
  have hbetterE : UniversalBetter E C := by
    have hEqED : UniversalEqual E D₂ := universalEqual_of_equivalent D₂ E (rowPermutedCode_equiv rho13 D₂)
    have hbetterED : UniversalBetter E D := universalBetter_of_equal_left E D₂ D hEqED hbD
    have hEqDC : UniversalEqual D C := universalEqual_of_equivalent C D (rowPermutedCode_equiv rho13 C)
    exact universalBetter_of_equal_right E D C hbetterED hEqDC
  have hmeasE : count E 1 + count E 2 + count E 4 < count C 1 + count C 2 + count C 4 := by
    rw [count_rho13_1 D₂ htD, count_rho13_2 D₂ htD, count_rho13_4 D₂ htD]
    rw [count_rho13_1 C h, count_rho13_2 C h, count_rho13_4 C h] at hmD
    omega
  exact ⟨E, hbetterE, htotE, hmeasE⟩
end N4Code
