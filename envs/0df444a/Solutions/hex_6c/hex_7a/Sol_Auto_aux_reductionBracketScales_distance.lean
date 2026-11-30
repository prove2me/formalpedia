-- Prove2me | solution 1 for Auto.aux_reductionBracketScales_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:48:08.476297+00:00
-- url     : https://prove2.me/submissions/5541a171-486c-40f4-a44d-c2ae251a4c59

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_1a.hex_cc.Thm_Auto_aux_reductionBracketLambda_within
public import Theorems.hex_95.hex_c1.Thm_Auto_aux_reductionBracketPrev_within
public import Theorems.hex_a9.hex_f2.Thm_Auto_aux_reductionBracketBase_within
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within
public import Theorems.hex_8d.hex_c7.Thm_Auto_aux_withinSequenceDistance_max
public import Theorems.hex_c4.hex_b9.Thm_Auto_aux_withinSequenceDistance_of_sequenceDistance_le


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (h : ℕ)
    (b : ReductionScaleTriple D.a × Fin 8) :
    ∀ r : Fin 2,
      SequenceDistance D.a (aux_reductionBracketScales D h b r) ≤
        ((1 + h : ℕ) : WithTop ℕ) := by
  rcases b with ⟨q, slot⟩
  intro r
  have hleft : SequenceDistance D.a q.left ≤ ((1 + h : ℕ) : WithTop ℕ) := by
    calc
      SequenceDistance D.a q.left ≤ (1 : WithTop ℕ) := q.left_distance
      _ ≤ ((1 + h : ℕ) : WithTop ℕ) := by norm_cast; omega
  have hright : SequenceDistance D.a q.right ≤ ((1 + h : ℕ) : WithTop ℕ) := by
    calc
      SequenceDistance D.a q.right ≤ (1 : WithTop ℕ) := q.right_distance
      _ ≤ ((1 + h : ℕ) : WithTop ℕ) := by norm_cast; omega
  have hprevzero : SequenceDistance D.a (aux_reductionBracketPrev D) ≤ (1 : WithTop ℕ) :=
    aux_sequenceDistance_le_of_within (aux_reductionBracketPrev_within D)
  have hprev : SequenceDistance D.a (aux_reductionBracketPrev D) ≤
      ((1 + h : ℕ) : WithTop ℕ) := by
    calc
      SequenceDistance D.a (aux_reductionBracketPrev D) ≤ (1 : WithTop ℕ) := hprevzero
      _ ≤ ((1 + h : ℕ) : WithTop ℕ) := by norm_cast; omega
  have hleftwithin : WithinSequenceDistance D.a q.left 1 :=
    Auto.aux_withinSequenceDistance_of_sequenceDistance_le
      D.a_spaced q.left_distance
  have hrightwithin : WithinSequenceDistance D.a q.right 1 :=
    Auto.aux_withinSequenceDistance_of_sequenceDistance_le
      D.a_spaced q.right_distance
  have hmaxwithin : WithinSequenceDistance D.a
      (aux_reductionBracketMax q.left q.right) 1 :=
    aux_withinSequenceDistance_max hleftwithin hrightwithin
  have hmaxzero : SequenceDistance D.a (aux_reductionBracketMax q.left q.right) ≤
      (1 : WithTop ℕ) := aux_sequenceDistance_le_of_within hmaxwithin
  have hmax : SequenceDistance D.a (aux_reductionBracketMax q.left q.right) ≤
      ((1 + h : ℕ) : WithTop ℕ) := by
    calc
      SequenceDistance D.a (aux_reductionBracketMax q.left q.right) ≤ (1 : WithTop ℕ) :=
        hmaxzero
      _ ≤ ((1 + h : ℕ) : WithTop ℕ) := by norm_cast; omega
  have hmaxPrevLeftWithin : WithinSequenceDistance D.a
      (aux_reductionBracketMax (aux_reductionBracketPrev D) q.left) 1 :=
    aux_withinSequenceDistance_max (aux_reductionBracketPrev_within D) hleftwithin
  have hmaxPrevRightWithin : WithinSequenceDistance D.a
      (aux_reductionBracketMax (aux_reductionBracketPrev D) q.right) 1 :=
    aux_withinSequenceDistance_max (aux_reductionBracketPrev_within D) hrightwithin
  have hmaxBaseLeftWithin : WithinSequenceDistance D.a
      (aux_reductionBracketMax D.a q.left) 1 :=
    aux_withinSequenceDistance_max (aux_reductionBracketBase_within D 1) hleftwithin
  have hmaxBaseRightWithin : WithinSequenceDistance D.a
      (aux_reductionBracketMax D.a q.right) 1 :=
    aux_withinSequenceDistance_max (aux_reductionBracketBase_within D 1) hrightwithin
  have hmaxPrevLeft : SequenceDistance D.a
      (aux_reductionBracketMax (aux_reductionBracketPrev D) q.left) ≤
        ((1 + h : ℕ) : WithTop ℕ) := by
    calc
      SequenceDistance D.a (aux_reductionBracketMax (aux_reductionBracketPrev D) q.left) ≤
          (1 : WithTop ℕ) := aux_sequenceDistance_le_of_within hmaxPrevLeftWithin
      _ ≤ ((1 + h : ℕ) : WithTop ℕ) := by norm_cast; omega
  have hmaxPrevRight : SequenceDistance D.a
      (aux_reductionBracketMax (aux_reductionBracketPrev D) q.right) ≤
        ((1 + h : ℕ) : WithTop ℕ) := by
    calc
      SequenceDistance D.a (aux_reductionBracketMax (aux_reductionBracketPrev D) q.right) ≤
          (1 : WithTop ℕ) := aux_sequenceDistance_le_of_within hmaxPrevRightWithin
      _ ≤ ((1 + h : ℕ) : WithTop ℕ) := by norm_cast; omega
  have hmaxBaseLeft : SequenceDistance D.a (aux_reductionBracketMax D.a q.left) ≤
      ((1 + h : ℕ) : WithTop ℕ) := by
    calc
      SequenceDistance D.a (aux_reductionBracketMax D.a q.left) ≤ (1 : WithTop ℕ) :=
        aux_sequenceDistance_le_of_within hmaxBaseLeftWithin
      _ ≤ ((1 + h : ℕ) : WithTop ℕ) := by norm_cast; omega
  have hmaxBaseRight : SequenceDistance D.a (aux_reductionBracketMax D.a q.right) ≤
      ((1 + h : ℕ) : WithTop ℕ) := by
    calc
      SequenceDistance D.a (aux_reductionBracketMax D.a q.right) ≤ (1 : WithTop ℕ) :=
        aux_sequenceDistance_le_of_within hmaxBaseRightWithin
      _ ≤ ((1 + h : ℕ) : WithTop ℕ) := by norm_cast; omega
  have hlam : SequenceDistance D.a (aux_reductionBracketLambda D h) ≤
      ((1 + h : ℕ) : WithTop ℕ) := by
    calc
      SequenceDistance D.a (aux_reductionBracketLambda D h) ≤ (h : WithTop ℕ) :=
        aux_sequenceDistance_le_of_within (aux_reductionBracketLambda_within D h)
      _ ≤ ((1 + h : ℕ) : WithTop ℕ) := by norm_cast; omega
  by_cases hh : h = 0
  · subst h
    norm_num at hleft hright hprev hmax hmaxPrevLeft hmaxPrevRight hmaxBaseLeft hmaxBaseRight hlam
    by_cases hu : q.orientation = 0
    · fin_cases slot <;> fin_cases r <;>
        simp only [aux_reductionBracketScales, hu, Fin.zero_eta, Fin.isValue,
          Fin.mk_one]
      all_goals assumption
    · fin_cases slot <;> fin_cases r <;>
        simp only [aux_reductionBracketScales, hu, Fin.zero_eta, Fin.isValue,
          Fin.mk_one]
      all_goals assumption
  · by_cases hu : q.orientation = 0
    · fin_cases slot <;> fin_cases r <;>
        simp only [aux_reductionBracketScales, hh, hu, Fin.zero_eta, Fin.isValue,
          Fin.mk_one]
      all_goals assumption
    · fin_cases slot <;> fin_cases r <;>
        simp only [aux_reductionBracketScales, hh, hu, Fin.zero_eta, Fin.isValue,
          Fin.mk_one]
      all_goals assumption
end Auto
