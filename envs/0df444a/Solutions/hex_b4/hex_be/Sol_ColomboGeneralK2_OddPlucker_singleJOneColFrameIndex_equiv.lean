-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.singleJOneColFrameIndex_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:17.477296+00:00
-- url     : https://prove2.me/submissions/431635b7-0b6f-4ea1-845a-babf5d367b4d

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {n : Nat} (p : Fin (n + 3))
    (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2)) (i : Fin (n + 1)) :
    singleJOneColFrameIndex p ((singleSumEquiv n).symm i) =
      smallJOneEmb p hpLast i := by
  rcases h : (singleSumEquiv n).symm i with x | x
  · have hi : i = singleSumEquiv n (Sum.inl x) := by rw [← h]; simp
    subst i
    fin_cases x
    have harg : singleSumEquiv n (Sum.inl ⟨0, by omega⟩) = (0 : Fin (n + 1)) := by
      apply Fin.ext
      simp [singleSumEquiv]
    rw [harg]
    change (0 : Fin (n + 3)) = prefixEmb n ((p.castLT hpLast).succAbove 0)
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · change (0 : Fin (n + 2)) < p.castLT hpLast
      exact hp0
  · have hi : i = singleSumEquiv n (Sum.inr x) := by rw [← h]; simp
    subst i
    have harg : singleSumEquiv n (Sum.inr x) = x.succ := by
      apply Fin.ext
      simp [singleSumEquiv]
    rw [harg]
    apply Fin.ext
    change ((p.succAbove ⟨(x : Nat) + 1, by omega⟩ : Fin (n + 3)) : Nat) =
      (((p.castLT hpLast).succAbove x.succ : Fin (n + 2)) : Nat)
    by_cases h : (⟨(x : Nat) + 1, by omega⟩ : Fin (n + 2)).castSucc < p
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      have h' : x.succ.castSucc < p.castLT hpLast := by
        change (x : Nat) + 1 < (p : Nat)
        exact h
      rw [Fin.succAbove_of_castSucc_lt _ _ h']
      rfl
    · have hle : p ≤ (⟨(x : Nat) + 1, by omega⟩ : Fin (n + 2)).castSucc := le_of_not_gt h
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      have hle' : p.castLT hpLast ≤ x.succ.castSucc := by
        change (p : Nat) ≤ (x : Nat) + 1
        exact hle
      rw [Fin.succAbove_of_le_castSucc _ _ hle']
      rfl
end ColomboGeneralK2.OddPlucker
