-- Prove2me | solution 1 for ParityEntropyCodeV3.walsh_mul_eq_xor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:57:38.294437+00:00
-- url     : https://prove2.me/submissions/5c73fdb6-34bb-4edc-9bde-be2b226c9285

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
import Theorems.hex_43.hex_f8.Thm_ParityEntropyCodeV3_bit_eq_one_iff_testBit
import Theorems.hex_cf.hex_6c.Thm_ParityEntropyCodeV3_bit_eq_zero_iff_testBit
import Theorems.hex_35.hex_4f.Thm_ParityEntropyCodeV3_spinBit_sq

open ParityEntropyCodeV3

theorem solution (n S T x : Nat) :
    walsh n S x * walsh n T x = walsh n (S ^^^ T) x := by
  induction n with
  | zero => simp [walsh]
  | succ k ih =>
    simp only [walsh]
    have htb : (S ^^^ T).testBit k = xor (S.testBit k) (T.testBit k) := Nat.testBit_xor S T k
    cases hS : S.testBit k <;> cases hT : T.testBit k
    · have hS0 := (bit_eq_zero_iff_testBit S k).mpr hS
      have hT0 := (bit_eq_zero_iff_testBit T k).mpr hT
      have hST0 := (bit_eq_zero_iff_testBit (S ^^^ T) k).mpr (by rw [htb, hS, hT]; rfl)
      simp [hS0, hT0, hST0, ih]
    · have hS0 := (bit_eq_zero_iff_testBit S k).mpr hS
      have hT1 := (bit_eq_one_iff_testBit T k).mpr hT
      have hST1 := (bit_eq_one_iff_testBit (S ^^^ T) k).mpr (by rw [htb, hS, hT]; rfl)
      simp only [hS0, hT1, hST1, beq_self_eq_true, ite_true]
      have h01 : ((0 == 1) = true) = False := by decide
      simp only [h01, ite_false]
      rw [Int.mul_left_comm, ih]
    · have hS1 := (bit_eq_one_iff_testBit S k).mpr hS
      have hT0 := (bit_eq_zero_iff_testBit T k).mpr hT
      have hST1 := (bit_eq_one_iff_testBit (S ^^^ T) k).mpr (by rw [htb, hS, hT]; rfl)
      simp only [hS1, hT0, hST1, beq_self_eq_true, ite_true]
      have h01 : ((0 == 1) = true) = False := by decide
      simp only [h01, ite_false]
      rw [Int.mul_assoc, ih]
    · have hS1 := (bit_eq_one_iff_testBit S k).mpr hS
      have hT1 := (bit_eq_one_iff_testBit T k).mpr hT
      have hST0 := (bit_eq_zero_iff_testBit (S ^^^ T) k).mpr (by rw [htb, hS, hT]; rfl)
      simp only [hS1, hT1, hST0, beq_self_eq_true, ite_true]
      have h01 : ((0 == 1) = true) = False := by decide
      simp only [h01, ite_false]
      have hsq := spinBit_sq x k
      calc spinBit x k * walsh k S x * (spinBit x k * walsh k T x)
          = (spinBit x k * spinBit x k) * (walsh k S x * walsh k T x) := by grind
        _ = 1 * walsh k (S ^^^ T) x := by rw [hsq, ih]
        _ = walsh k (S ^^^ T) x := Int.one_mul _
