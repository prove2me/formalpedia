-- Prove2me | solution 1 for N4Code.residue_zero_column_dominated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:51:49.994352+00:00
-- url     : https://prove2.me/submissions/1c7daa41-095d-424d-bb75-bcdd9637ee99

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_4f.hex_bd.Thm_N4Code_universalEqual_symm
import Theorems.hex_bc.hex_fc.Thm_N4Code_universalStrictBetter_of_eq_right
import Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left
import Theorems.hex_5f.hex_89.Thm_N4Code_linear_equiv_linearCode
import Theorems.hex_36.hex_03.Thm_N4Code_universalStrictBetter_of_better_right
import Theorems.hex_3f.hex_73.Thm_N4Code_all_odd_counts_of_equivalent
import Theorems.hex_04.hex_c6.Thm_N4Code_linear_zero_to_nozero
import Theorems.hex_88.hex_35.Thm_N4Code_equivalent_symm
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} (I1 I2 : Code n)
    (hlinI1 : IsLinear I1) (hlinI2 : IsLinear I2)
    (hEqI : UniversalEqual I1 I2)
    (hnot1 : ¬ (Odd (count I1 3) ∧ Odd (count I1 5) ∧ Odd (count I1 6)))
    (hnot2 : ¬ (Odd (count I2 3) ∧ Odd (count I2 5) ∧ Odd (count I2 6)))
    (engine : ∀ a b c : ℕ, ∀ hsum : a + b + c = n,
        ¬ Equivalent I1 (linCode a b c hsum) → ¬ Equivalent I2 (linCode a b c hsum) →
          UniversalStrictBetter I1 (linCode a b c hsum) ∧
          UniversalStrictBetter I2 (linCode a b c hsum))
    {D : Code n} (hlin : IsLinear D) (hz : 1 ≤ count D 0)
    (_hne1 : ¬ Equivalent I1 D) (_hne2 : ¬ Equivalent I2 D) :
    UniversalStrictBetter I1 D ∧ UniversalStrictBetter I2 D := by
  rcases linear_zero_to_nozero D hlin hz with ⟨D', hlin', hz0, hbetter, hflag⟩
  have hEq' : Equivalent D'
      (linCode (count D' 3) (count D' 5) (count D' 6) (linear_count_sum_eq D' hlin' hz0)) := by
    simpa [linCode] using (linear_equiv_linearCode D' hlin' hz0)
  have hI1gtD : UniversalStrictBetter I1 D := by
    by_cases hEqI1 : Equivalent I1 D'
    · -- I1 ~ D': the strict chain or the all-odd contradiction gives I1 > D
      rcases hflag with hstrict | hallodd
      · have hID' : UniversalEqual I1 D' := universalEqual_of_equivalent D' I1 (equivalent_symm hEqI1)
        exact universalStrictBetter_of_eq_right hID' hstrict
      · exfalso
        have hoddI1 : Odd (count I1 3) ∧ Odd (count I1 5) ∧ Odd (count I1 6) :=
          all_odd_counts_of_equivalent (C := D') (C' := I1) hlin' hlinI1 (equivalent_symm hEqI1) hallodd
        exact hnot1 hoddI1
    · by_cases hEqI2 : Equivalent I2 D'
      · -- D' ~ I2: I2 > D (strict chain) or contradiction (all-odd)
        rcases hflag with hstrict | hallodd
        · have hI2gtD : UniversalStrictBetter I2 D := by
            have hID' : UniversalEqual I2 D' := universalEqual_of_equivalent D' I2 (equivalent_symm hEqI2)
            exact universalStrictBetter_of_eq_right hID' hstrict
          exact universalStrictBetter_of_eq_right hEqI hI2gtD
        · exfalso
          have hoddI2 : Odd (count I2 3) ∧ Odd (count I2 5) ∧ Odd (count I2 6) :=
            all_odd_counts_of_equivalent (C := D') (C' := I2) hlin' hlinI2 (equivalent_symm hEqI2) hallodd
          exact hnot2 hoddI2
      · -- neither ideal is equivalent to D': use the main descent on D'
        have hneC1' : ¬ Equivalent I1
            (linCode (count D' 3) (count D' 5) (count D' 6) (linear_count_sum_eq D' hlin' hz0)) := by
          intro hc
          exact hEqI1 (equivalent_trans hc (equivalent_symm hEq'))
        have hneC2' : ¬ Equivalent I2
            (linCode (count D' 3) (count D' 5) (count D' 6) (linear_count_sum_eq D' hlin' hz0)) := by
          intro hc
          exact hEqI2 (equivalent_trans hc (equivalent_symm hEq'))
        have hDom' := engine (count D' 3) (count D' 5) (count D' 6)
          (linear_count_sum_eq D' hlin' hz0) hneC1' hneC2'
        have hI1gtD' : UniversalStrictBetter I1 D' :=
          universalStrictBetter_of_eq_left hDom'.1
            (universalEqual_of_equivalent D' (linCode (count D' 3) (count D' 5) (count D' 6) (linear_count_sum_eq D' hlin' hz0)) hEq')
        exact universalStrictBetter_of_better_right hI1gtD' hbetter
  have hI2gtD : UniversalStrictBetter I2 D := by
    by_cases hEqI2 : Equivalent I2 D'
    · -- I2 ~ D': the strict chain or the all-odd contradiction gives I2 > D
      rcases hflag with hstrict | hallodd
      · have hID' : UniversalEqual I2 D' := universalEqual_of_equivalent D' I2 (equivalent_symm hEqI2)
        exact universalStrictBetter_of_eq_right hID' hstrict
      · exfalso
        have hoddI2 : Odd (count I2 3) ∧ Odd (count I2 5) ∧ Odd (count I2 6) :=
          all_odd_counts_of_equivalent (C := D') (C' := I2) hlin' hlinI2 (equivalent_symm hEqI2) hallodd
        exact hnot2 hoddI2
    · by_cases hEqI1 : Equivalent I1 D'
      · -- D' ~ I1: I1 > D (strict chain) or contradiction (all-odd)
        rcases hflag with hstrict | hallodd
        · have hI1gtD' : UniversalStrictBetter I1 D := by
            have hID' : UniversalEqual I1 D' := universalEqual_of_equivalent D' I1 (equivalent_symm hEqI1)
            exact universalStrictBetter_of_eq_right hID' hstrict
          exact universalStrictBetter_of_eq_right (universalEqual_symm hEqI) hI1gtD'
        · exfalso
          have hoddI1 : Odd (count I1 3) ∧ Odd (count I1 5) ∧ Odd (count I1 6) :=
            all_odd_counts_of_equivalent (C := D') (C' := I1) hlin' hlinI1 (equivalent_symm hEqI1) hallodd
          exact hnot1 hoddI1
      · -- neither ideal is equivalent to D': use the main descent on D'
        have hneC1' : ¬ Equivalent I1
            (linCode (count D' 3) (count D' 5) (count D' 6) (linear_count_sum_eq D' hlin' hz0)) := by
          intro hc
          exact hEqI1 (equivalent_trans hc (equivalent_symm hEq'))
        have hneC2' : ¬ Equivalent I2
            (linCode (count D' 3) (count D' 5) (count D' 6) (linear_count_sum_eq D' hlin' hz0)) := by
          intro hc
          exact hEqI2 (equivalent_trans hc (equivalent_symm hEq'))
        have hDom' := engine (count D' 3) (count D' 5) (count D' 6)
          (linear_count_sum_eq D' hlin' hz0) hneC1' hneC2'
        have hI2gtD' : UniversalStrictBetter I2 D' :=
          universalStrictBetter_of_eq_left hDom'.2
            (universalEqual_of_equivalent D' (linCode (count D' 3) (count D' 5) (count D' 6) (linear_count_sum_eq D' hlin' hz0)) hEq')
        exact universalStrictBetter_of_better_right hI2gtD' hbetter
  exact ⟨hI1gtD, hI2gtD⟩
end N4Code
