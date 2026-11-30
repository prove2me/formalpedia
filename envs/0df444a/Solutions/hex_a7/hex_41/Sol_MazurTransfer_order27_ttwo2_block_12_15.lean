-- Prove2me | solution 1 for MazurTransfer.order27_ttwo2_block_12_15
-- status  : ACCEPTED   (prove)
-- author  : @Vas
-- created : 2026-10-06T16:55:36.186147+00:00
-- url     : https://prove2.me/submissions/60046ab2-17ce-41f8-a047-e895fb837ef9

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
import Theorems.hex_dc.hex_36.Thm_MazurTransfer_order27_ttwo2_coefficients
namespace MazurTransfer.Order27TTwo2Polynomial
open Polynomial

lemma bridge_coeff_table_p_tlNSqP0c6 (f : ℚ) (n : ℕ) :
 (p_tlNSqP0c6 f).coeff n = c_tlNSqP0c6 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).1

lemma bridge_coeff_table_p_tlNSqP0c7 (f : ℚ) (n : ℕ) :
 (p_tlNSqP0c7 f).coeff n = c_tlNSqP0c7 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.1

lemma bridge_coeff_table_p_tlNSqP0c8 (f : ℚ) (n : ℕ) :
 (p_tlNSqP0c8 f).coeff n = c_tlNSqP0c8 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.1

lemma bridge_coeff_table_p_tlNSqP1c0 (f : ℚ) (n : ℕ) :
 (p_tlNSqP1c0 f).coeff n = c_tlNSqP1c0 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.1

lemma bridge_coeff_table_p_tlD0 (f : ℚ) (n : ℕ) :
 (p_tlD0 f).coeff n = c_tlD0 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.1

lemma bridge_coeff_table_p_tlD1 (f : ℚ) (n : ℕ) :
 (p_tlD1 f).coeff n = c_tlD1 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.1

lemma bridge_coeff_table_p_tlT0 (f : ℚ) (n : ℕ) :
 (p_tlT0 f).coeff n = c_tlT0 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlT1 (f : ℚ) (n : ℕ) :
 (p_tlT1 f).coeff n = c_tlT1 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlT2 (f : ℚ) (n : ℕ) :
 (p_tlT2 f).coeff n = c_tlT2 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlT3 (f : ℚ) (n : ℕ) :
 (p_tlT3 f).coeff n = c_tlT3 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c0 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c0 f).coeff n = c_tlTTwoP2c0 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c1 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c1 f).coeff n = c_tlTTwoP2c1 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c2 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c2 f).coeff n = c_tlTTwoP2c2 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c3 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c3 f).coeff n = c_tlTTwoP2c3 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c4 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c4 f).coeff n = c_tlTTwoP2c4 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c5 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c5 f).coeff n = c_tlTTwoP2c5 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c6 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c6 f).coeff n = c_tlTTwoP2c6 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c7 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c7 f).coeff n = c_tlTTwoP2c7 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c8 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c8 f).coeff n = c_tlTTwoP2c8 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c9 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c9 f).coeff n = c_tlTTwoP2c9 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c10 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c10 f).coeff n = c_tlTTwoP2c10 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c11 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c11 f).coeff n = c_tlTTwoP2c11 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c12 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c12 f).coeff n = c_tlTTwoP2c12 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c13 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c13 f).coeff n = c_tlTTwoP2c13 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c14 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c14 f).coeff n = c_tlTTwoP2c14 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoP2c15 (f : ℚ) (n : ℕ) :
 (p_tlTTwoP2c15 f).coeff n = c_tlTTwoP2c15 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoQ2c0 (f : ℚ) (n : ℕ) :
 (p_tlTTwoQ2c0 f).coeff n = c_tlTTwoQ2c0 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoQ2c1 (f : ℚ) (n : ℕ) :
 (p_tlTTwoQ2c1 f).coeff n = c_tlTTwoQ2c1 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoQ2c2 (f : ℚ) (n : ℕ) :
 (p_tlTTwoQ2c2 f).coeff n = c_tlTTwoQ2c2 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoQ2c3 (f : ℚ) (n : ℕ) :
 (p_tlTTwoQ2c3 f).coeff n = c_tlTTwoQ2c3 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoQ2c4 (f : ℚ) (n : ℕ) :
 (p_tlTTwoQ2c4 f).coeff n = c_tlTTwoQ2c4 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoQ2c5 (f : ℚ) (n : ℕ) :
 (p_tlTTwoQ2c5 f).coeff n = c_tlTTwoQ2c5 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma bridge_coeff_table_p_tlTTwoQ2c6 (f : ℚ) (n : ℕ) :
 (p_tlTTwoQ2c6 f).coeff n = c_tlTTwoQ2c6 f n := by
 exact (MazurTransfer.order27_ttwo2_coefficients f n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

lemma fixed_tlNSqP0c6_0 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 0 = ((4021104 * f ^ 38) + (((-574661) * f ^ 37) + (43678 * f ^ 36))) := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 0
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_1 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 1 = (((332620338 * f ^ 38) + ((-79730223) * f ^ 37)) + ((16716561 * f ^ 36) + (((-2699651) * f ^ 35) + (240229 * f ^ 34)))) := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 1
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_2 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 2 = ((((-1959075772) * f ^ 37) + (520046251 * f ^ 36)) + (((-123128650) * f ^ 35) + (26911302 * f ^ 34))) := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 2
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_3 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 3 = ((((-14480162395) * f ^ 37) + (5336573547 * f ^ 36)) + (((-1684033063) * f ^ 35) + (446921244 * f ^ 34))) := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 3
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_4 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 4 = ((((-40301252435) * f ^ 37) + (19324502543 * f ^ 36)) + (((-8054881057) * f ^ 35) + (2923733345 * f ^ 34))) := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 4
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_5 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 5 = ((((-32398207133) * f ^ 37) + (23444703370 * f ^ 36)) + (((-14587014079) * f ^ 35) + ((7696266159 * f ^ 34) + ((-3396302010) * f ^ 33)))) := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 5
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_6 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 6 = ((((-5532862959) * f ^ 37) + (5677631518 * f ^ 36)) + (((-5273938466) * f ^ 35) + ((4341546105 * f ^ 34) + ((-3109394520) * f ^ 33)))) := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 6
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_7 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 7 = ((((-471215810) * f ^ 37) + (578145396 * f ^ 36)) + (((-675761208) * f ^ 35) + ((726553137 * f ^ 34) + ((-699743799) * f ^ 33)))) := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 7
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_8 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 8 = ((((-15810349) * f ^ 37) + (20896998 * f ^ 36)) + (((-27282705) * f ^ 35) + ((35835253 * f ^ 34) + ((-45811712) * f ^ 33)))) := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 8
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_9 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 9
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_10 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 10
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_11 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 11
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_12 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 12
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_13 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 13
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_14 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 14
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_15 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 15
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c6_16 (f : ℚ) :
 (p_tlNSqP0c6 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c6 f 16
 unfold c_tlNSqP0c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_0 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 0 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 0
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_1 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 1 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 1
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_2 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 2 = (((-4987535) * f ^ 33) + (545975 * f ^ 32)) := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 2
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_3 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 3 = ((((-100899075) * f ^ 33) + (21228805 * f ^ 32)) + (((-4468689) * f ^ 31) + (655170 * f ^ 30))) := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 3
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_4 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 4 = ((((-923673626) * f ^ 33) + ((249151258 * f ^ 32) + ((-54539109) * f ^ 31))) + ((9508706 * f ^ 30) + (((-1879291) * f ^ 29) + (436780 * f ^ 28)))) := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 4
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_5 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 5 = (((1244658560 * f ^ 32) + (((-384121243) * f ^ 31) + (103978380 * f ^ 30))) + ((((-24679490) * f ^ 29) + (3961077 * f ^ 28)) + (((-274205) * f ^ 27) + (152873 * f ^ 26)))) := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 5
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_6 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 6 = (((1899927618 * f ^ 32) + (((-965656606) * f ^ 31) + (395674345 * f ^ 30))) + ((((-127543278) * f ^ 29) + (33031351 * f ^ 28)) + (((-8298501) * f ^ 27) + (1906384 * f ^ 26)))) := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 6
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_7 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 7 = (((595331006 * f ^ 32) + (((-443261715) * f ^ 31) + (286960753 * f ^ 30))) + ((((-159602807) * f ^ 29) + (73676336 * f ^ 28)) + (((-26895776) * f ^ 27) + (6831379 * f ^ 26)))) := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 7
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_8 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 8 = (((54167208 * f ^ 32) + (((-56489136) * f ^ 31) + (50834063 * f ^ 30))) + ((((-38973225) * f ^ 29) + (25174006 * f ^ 28)) + (((-13826978) * f ^ 27) + (6265354 * f ^ 26)))) := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 8
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_9 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 9
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_10 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 10
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_11 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 11
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_12 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 12
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_13 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 13
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_14 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 14
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_15 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 15
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c7_16 (f : ℚ) :
 (p_tlNSqP0c7 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c7 f 16
 unfold c_tlNSqP0c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_0 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 0 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 0
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_1 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 1 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 1
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_2 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 2 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 2
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_3 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 3 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 3
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_4 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 4 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 4
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_5 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 5 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 5
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_6 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 6 = (((-22897) * f ^ 25) + (21839 * f ^ 24)) := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 6
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_7 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 7 = (((-1195388) * f ^ 25) + ((441053 * f ^ 24) + ((-21839) * f ^ 23))) := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 7
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_8 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 8 = (((-2406876) * f ^ 25) + ((711824 * f ^ 24) + (1516 * f ^ 23))) := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 8
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_9 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 9
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_10 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 10
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_11 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 11
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_12 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 12
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_13 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 13
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_14 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 14
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_15 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 15
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP0c8_16 (f : ℚ) :
 (p_tlNSqP0c8 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP0c8 f 16
 unfold c_tlNSqP0c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_0 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 0 = (((((-1) * f ^ 78) + (((-8) * f ^ 77) + (684 * f ^ 76))) + (((-11777) * f ^ 75) + ((122583 * f ^ 74) + ((-956853) * f ^ 73)))) + (((6185230 * f ^ 72) + (((-34928490) * f ^ 71) + (176813698 * f ^ 70))) + (((-809180337) * f ^ 69) + ((3349280173 * f ^ 68) + ((-12522632212) * f ^ 67))))) := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 0
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_1 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 1 = (((((-3) * f ^ 76) + ((-24) * f ^ 75)) + ((2055 * f ^ 74) + (((-35293) * f ^ 73) + (365670 * f ^ 72)))) + ((((-2840469) * f ^ 71) + (18286209 * f ^ 70)) + (((-102944224) * f ^ 69) + ((519817160 * f ^ 68) + ((-2372980949) * f ^ 67))))) := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 1
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_2 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 2 = (((((-3) * f ^ 74) + ((-18) * f ^ 73)) + ((2121 * f ^ 72) + ((-39216) * f ^ 71))) + (((424032 * f ^ 70) + ((-3380715) * f ^ 69)) + ((22127433 * f ^ 68) + (((-126044597) * f ^ 67) + (642917972 * f ^ 66))))) := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 2
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_3 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 3 = ((((-1) * f ^ 72) + (((-3) * f ^ 71) + (729 * f ^ 70))) + ((((-15153) * f ^ 69) + (177524 * f ^ 68)) + (((-1501154) * f ^ 67) + (10273541 * f ^ 66)))) := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 3
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_4 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 4 = ((5 * f ^ 67) + ((-148) * f ^ 66)) := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 4
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_5 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 5 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 5
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_6 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 6 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 6
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_7 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 7 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 7
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_8 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 8
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_9 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 9
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_10 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 10
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_11 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 11
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_12 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 12
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_13 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 13
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_14 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 14
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_15 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 15
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlNSqP1c0_16 (f : ℚ) :
 (p_tlNSqP1c0 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlNSqP1c0 f 16
 unfold c_tlNSqP1c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_0 (f : ℚ) :
 (p_tlD0 f).coeff 0 = 0 := by
 have h := bridge_coeff_table_p_tlD0 f 0
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_1 (f : ℚ) :
 (p_tlD0 f).coeff 1 = 0 := by
 have h := bridge_coeff_table_p_tlD0 f 1
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_2 (f : ℚ) :
 (p_tlD0 f).coeff 2 = ((((1 * f ^ 24) + (((-10) * f ^ 23) + (49 * f ^ 22))) + ((((-156) * f ^ 21) + (360 * f ^ 20)) + (((-636) * f ^ 19) + (886 * f ^ 18)))) + ((((-988) * f ^ 17) + ((886 * f ^ 16) + ((-636) * f ^ 15))) + (((360 * f ^ 14) + ((-156) * f ^ 13)) + ((49 * f ^ 12) + ((-10) * f ^ 11))))) := by
 have h := bridge_coeff_table_p_tlD0 f 2
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_3 (f : ℚ) :
 (p_tlD0 f).coeff 3 = (((((-2) * f ^ 21) + (16 * f ^ 20)) + (((-66) * f ^ 19) + ((186 * f ^ 18) + ((-396) * f ^ 17)))) + (((666 * f ^ 16) + (((-902) * f ^ 15) + (988 * f ^ 14))) + (((-870) * f ^ 13) + ((606 * f ^ 12) + ((-324) * f ^ 11))))) := by
 have h := bridge_coeff_table_p_tlD0 f 3
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_4 (f : ℚ) :
 (p_tlD0 f).coeff 4 = ((((1 * f ^ 18) + ((-4) * f ^ 17)) + ((9 * f ^ 16) + ((-18) * f ^ 15))) + (((38 * f ^ 14) + ((-80) * f ^ 13)) + ((143 * f ^ 12) + (((-200) * f ^ 11) + (213 * f ^ 10))))) := by
 have h := bridge_coeff_table_p_tlD0 f 4
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_5 (f : ℚ) :
 (p_tlD0 f).coeff 5 = ((((-2) * f ^ 14) + (8 * f ^ 13)) + (((-22) * f ^ 12) + ((46 * f ^ 11) + ((-70) * f ^ 10)))) := by
 have h := bridge_coeff_table_p_tlD0 f 5
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_6 (f : ℚ) :
 (p_tlD0 f).coeff 6 = (1 * f ^ 10) := by
 have h := bridge_coeff_table_p_tlD0 f 6
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_7 (f : ℚ) :
 (p_tlD0 f).coeff 7 = 0 := by
 have h := bridge_coeff_table_p_tlD0 f 7
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_8 (f : ℚ) :
 (p_tlD0 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlD0 f 8
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_9 (f : ℚ) :
 (p_tlD0 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlD0 f 9
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_10 (f : ℚ) :
 (p_tlD0 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlD0 f 10
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_11 (f : ℚ) :
 (p_tlD0 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlD0 f 11
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_12 (f : ℚ) :
 (p_tlD0 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlD0 f 12
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_13 (f : ℚ) :
 (p_tlD0 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlD0 f 13
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_14 (f : ℚ) :
 (p_tlD0 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlD0 f 14
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_15 (f : ℚ) :
 (p_tlD0 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlD0 f 15
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD0_16 (f : ℚ) :
 (p_tlD0 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlD0 f 16
 unfold c_tlD0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_0 (f : ℚ) :
 (p_tlD1 f).coeff 0 = 0 := by
 have h := bridge_coeff_table_p_tlD1 f 0
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_1 (f : ℚ) :
 (p_tlD1 f).coeff 1 = 0 := by
 have h := bridge_coeff_table_p_tlD1 f 1
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_2 (f : ℚ) :
 (p_tlD1 f).coeff 2 = (1 * f ^ 10) := by
 have h := bridge_coeff_table_p_tlD1 f 2
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_3 (f : ℚ) :
 (p_tlD1 f).coeff 3 = ((126 * f ^ 10) + (((-32) * f ^ 9) + (4 * f ^ 8))) := by
 have h := bridge_coeff_table_p_tlD1 f 3
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_4 (f : ℚ) :
 (p_tlD1 f).coeff 4 = ((((-168) * f ^ 9) + (94 * f ^ 8)) + (((-34) * f ^ 7) + (6 * f ^ 6))) := by
 have h := bridge_coeff_table_p_tlD1 f 4
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_5 (f : ℚ) :
 (p_tlD1 f).coeff 5 = (((78 * f ^ 9) + (((-58) * f ^ 8) + (22 * f ^ 7))) + ((4 * f ^ 6) + (((-10) * f ^ 5) + (4 * f ^ 4)))) := by
 have h := bridge_coeff_table_p_tlD1 f 5
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_6 (f : ℚ) :
 (p_tlD1 f).coeff 6 = ((((-3) * f ^ 8) + ((10 * f ^ 7) + ((-19) * f ^ 6))) + (((20 * f ^ 5) + ((-14) * f ^ 4)) + ((4 * f ^ 3) + (1 * f ^ 2)))) := by
 have h := bridge_coeff_table_p_tlD1 f 6
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_7 (f : ℚ) :
 (p_tlD1 f).coeff 7 = ((((-2) * f ^ 5) + (2 * f ^ 4)) + (((-2) * f ^ 3) + (2 * f))) := by
 have h := bridge_coeff_table_p_tlD1 f 7
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_8 (f : ℚ) :
 (p_tlD1 f).coeff 8 = 1 := by
 have h := bridge_coeff_table_p_tlD1 f 8
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_9 (f : ℚ) :
 (p_tlD1 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlD1 f 9
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_10 (f : ℚ) :
 (p_tlD1 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlD1 f 10
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_11 (f : ℚ) :
 (p_tlD1 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlD1 f 11
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_12 (f : ℚ) :
 (p_tlD1 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlD1 f 12
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_13 (f : ℚ) :
 (p_tlD1 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlD1 f 13
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_14 (f : ℚ) :
 (p_tlD1 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlD1 f 14
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_15 (f : ℚ) :
 (p_tlD1 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlD1 f 15
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlD1_16 (f : ℚ) :
 (p_tlD1 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlD1 f 16
 unfold c_tlD1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_0 (f : ℚ) :
 (p_tlT0 f).coeff 0 = ((((1 * f ^ 33) + (((-13) * f ^ 32) + (84 * f ^ 31))) + (((-358) * f ^ 30) + ((1126 * f ^ 29) + ((-2772) * f ^ 28)))) + (((5531 * f ^ 27) + (((-9143) * f ^ 26) + (12696 * f ^ 25))) + (((-14932) * f ^ 24) + ((14932 * f ^ 23) + ((-12696) * f ^ 22))))) := by
 have h := bridge_coeff_table_p_tlT0 f 0
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_1 (f : ℚ) :
 (p_tlT0 f).coeff 1 = ((((3 * f ^ 31) + ((-39) * f ^ 30)) + ((249 * f ^ 29) + (((-1044) * f ^ 28) + (3231 * f ^ 27)))) + ((((-7851) * f ^ 26) + ((15543 * f ^ 25) + ((-25668) * f ^ 24))) + ((35898 * f ^ 23) + (((-42912) * f ^ 22) + (44046 * f ^ 21))))) := by
 have h := bridge_coeff_table_p_tlT0 f 1
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_2 (f : ℚ) :
 (p_tlT0 f).coeff 2 = ((((3 * f ^ 29) + ((-45) * f ^ 28)) + ((309 * f ^ 27) + ((-1341) * f ^ 26))) + (((4200 * f ^ 25) + ((-10182) * f ^ 24)) + ((19929 * f ^ 23) + (((-32373) * f ^ 22) + (44478 * f ^ 21))))) := by
 have h := bridge_coeff_table_p_tlT0 f 2
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_3 (f : ℚ) :
 (p_tlT0 f).coeff 3 = (((1 * f ^ 27) + (((-18) * f ^ 26) + (144 * f ^ 25))) + ((((-702) * f ^ 24) + (2426 * f ^ 23)) + (((-6435) * f ^ 22) + (13688 * f ^ 21)))) := by
 have h := bridge_coeff_table_p_tlT0 f 3
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_4 (f : ℚ) :
 (p_tlT0 f).coeff 4 = (12 * f ^ 21) := by
 have h := bridge_coeff_table_p_tlT0 f 4
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_5 (f : ℚ) :
 (p_tlT0 f).coeff 5 = 0 := by
 have h := bridge_coeff_table_p_tlT0 f 5
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_6 (f : ℚ) :
 (p_tlT0 f).coeff 6 = 0 := by
 have h := bridge_coeff_table_p_tlT0 f 6
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_7 (f : ℚ) :
 (p_tlT0 f).coeff 7 = 0 := by
 have h := bridge_coeff_table_p_tlT0 f 7
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_8 (f : ℚ) :
 (p_tlT0 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlT0 f 8
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_9 (f : ℚ) :
 (p_tlT0 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlT0 f 9
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_10 (f : ℚ) :
 (p_tlT0 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlT0 f 10
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_11 (f : ℚ) :
 (p_tlT0 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlT0 f 11
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_12 (f : ℚ) :
 (p_tlT0 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlT0 f 12
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_13 (f : ℚ) :
 (p_tlT0 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlT0 f 13
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_14 (f : ℚ) :
 (p_tlT0 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlT0 f 14
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_15 (f : ℚ) :
 (p_tlT0 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlT0 f 15
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT0_16 (f : ℚ) :
 (p_tlT0 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlT0 f 16
 unfold c_tlT0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_0 (f : ℚ) :
 (p_tlT1 f).coeff 0 = ((((9143 * f ^ 21) + ((-5531) * f ^ 20)) + ((2772 * f ^ 19) + ((-1126) * f ^ 18))) + (((358 * f ^ 17) + ((-84) * f ^ 16)) + ((13 * f ^ 15) + ((-1) * f ^ 14)))) := by
 have h := bridge_coeff_table_p_tlT1 f 0
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_1 (f : ℚ) :
 (p_tlT1 f).coeff 1 = ((((-38838) * f ^ 20) + ((29313 * f ^ 19) + ((-18783) * f ^ 18))) + (((10077 * f ^ 17) + ((-4428) * f ^ 16)) + ((1539 * f ^ 15) + ((-399) * f ^ 14)))) := by
 have h := bridge_coeff_table_p_tlT1 f 1
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_2 (f : ℚ) :
 (p_tlT1 f).coeff 2 = ((((-52374) * f ^ 20) + ((53328 * f ^ 19) + ((-47184) * f ^ 18))) + (((36297 * f ^ 17) + ((-24159) * f ^ 16)) + ((13749 * f ^ 15) + ((-6549) * f ^ 14)))) := by
 have h := bridge_coeff_table_p_tlT1 f 2
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_3 (f : ℚ) :
 (p_tlT1 f).coeff 3 = ((((-23955) * f ^ 20) + ((35022 * f ^ 19) + ((-43163) * f ^ 18))) + (((45091 * f ^ 17) + ((-40068) * f ^ 16)) + ((30372 * f ^ 15) + ((-19699) * f ^ 14)))) := by
 have h := bridge_coeff_table_p_tlT1 f 3
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_4 (f : ℚ) :
 (p_tlT1 f).coeff 4 = ((((-144) * f ^ 20) + ((756 * f ^ 19) + ((-2487) * f ^ 18))) + (((5853 * f ^ 17) + ((-10476) * f ^ 16)) + ((14730 * f ^ 15) + ((-16539) * f ^ 14)))) := by
 have h := bridge_coeff_table_p_tlT1 f 4
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_5 (f : ℚ) :
 (p_tlT1 f).coeff 5 = (((-6) * f ^ 16) + ((90 * f ^ 15) + ((-426) * f ^ 14))) := by
 have h := bridge_coeff_table_p_tlT1 f 5
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_6 (f : ℚ) :
 (p_tlT1 f).coeff 6 = ((-1) * f ^ 14) := by
 have h := bridge_coeff_table_p_tlT1 f 6
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_7 (f : ℚ) :
 (p_tlT1 f).coeff 7 = 0 := by
 have h := bridge_coeff_table_p_tlT1 f 7
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_8 (f : ℚ) :
 (p_tlT1 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlT1 f 8
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_9 (f : ℚ) :
 (p_tlT1 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlT1 f 9
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_10 (f : ℚ) :
 (p_tlT1 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlT1 f 10
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_11 (f : ℚ) :
 (p_tlT1 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlT1 f 11
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_12 (f : ℚ) :
 (p_tlT1 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlT1 f 12
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_13 (f : ℚ) :
 (p_tlT1 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlT1 f 13
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_14 (f : ℚ) :
 (p_tlT1 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlT1 f 14
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_15 (f : ℚ) :
 (p_tlT1 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlT1 f 15
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT1_16 (f : ℚ) :
 (p_tlT1 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlT1 f 16
 unfold c_tlT1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_0 (f : ℚ) :
 (p_tlT2 f).coeff 0 = 0 := by
 have h := bridge_coeff_table_p_tlT2 f 0
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_1 (f : ℚ) :
 (p_tlT2 f).coeff 1 = ((69 * f ^ 13) + ((-6) * f ^ 12)) := by
 have h := bridge_coeff_table_p_tlT2 f 1
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_2 (f : ℚ) :
 (p_tlT2 f).coeff 2 = (((2520 * f ^ 13) + ((-738) * f ^ 12)) + ((147 * f ^ 11) + ((-15) * f ^ 10))) := by
 have h := bridge_coeff_table_p_tlT2 f 2
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_3 (f : ℚ) :
 (p_tlT2 f).coeff 3 = (((10962 * f ^ 13) + (((-5227) * f ^ 12) + (2103 * f ^ 11))) + (((-681) * f ^ 10) + ((159 * f ^ 9) + ((-20) * f ^ 8)))) := by
 have h := bridge_coeff_table_p_tlT2 f 3
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_4 (f : ℚ) :
 (p_tlT2 f).coeff 4 = ((((14922 * f ^ 13) + ((-10818) * f ^ 12)) + ((6279 * f ^ 11) + ((-2916) * f ^ 10))) + (((1098 * f ^ 9) + ((-345) * f ^ 8)) + ((90 * f ^ 7) + ((-15) * f ^ 6)))) := by
 have h := bridge_coeff_table_p_tlT2 f 4
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_5 (f : ℚ) :
 (p_tlT2 f).coeff 5 = ((((1164 * f ^ 13) + ((-2166) * f ^ 12)) + ((2916 * f ^ 11) + ((-2916) * f ^ 10))) + (((2166 * f ^ 9) + ((-1170) * f ^ 8)) + ((444 * f ^ 7) + ((-114) * f ^ 6)))) := by
 have h := bridge_coeff_table_p_tlT2 f 5
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_6 (f : ℚ) :
 (p_tlT2 f).coeff 6 = ((((9 * f ^ 13) + ((-31) * f ^ 12)) + ((65 * f ^ 11) + ((-123) * f ^ 10))) + (((210 * f ^ 9) + ((-297) * f ^ 8)) + ((321 * f ^ 7) + ((-243) * f ^ 6)))) := by
 have h := bridge_coeff_table_p_tlT2 f 6
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_7 (f : ℚ) :
 (p_tlT2 f).coeff 7 = ((((-6) * f ^ 8) + (18 * f ^ 7)) + (((-24) * f ^ 6) + (24 * f ^ 5))) := by
 have h := bridge_coeff_table_p_tlT2 f 7
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_8 (f : ℚ) :
 (p_tlT2 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlT2 f 8
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_9 (f : ℚ) :
 (p_tlT2 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlT2 f 9
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_10 (f : ℚ) :
 (p_tlT2 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlT2 f 10
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_11 (f : ℚ) :
 (p_tlT2 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlT2 f 11
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_12 (f : ℚ) :
 (p_tlT2 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlT2 f 12
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_13 (f : ℚ) :
 (p_tlT2 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlT2 f 13
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_14 (f : ℚ) :
 (p_tlT2 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlT2 f 14
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_15 (f : ℚ) :
 (p_tlT2 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlT2 f 15
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT2_16 (f : ℚ) :
 (p_tlT2 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlT2 f 16
 unfold c_tlT2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_0 (f : ℚ) :
 (p_tlT3 f).coeff 0 = 0 := by
 have h := bridge_coeff_table_p_tlT3 f 0
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_1 (f : ℚ) :
 (p_tlT3 f).coeff 1 = 0 := by
 have h := bridge_coeff_table_p_tlT3 f 1
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_2 (f : ℚ) :
 (p_tlT3 f).coeff 2 = 0 := by
 have h := bridge_coeff_table_p_tlT3 f 2
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_3 (f : ℚ) :
 (p_tlT3 f).coeff 3 = 0 := by
 have h := bridge_coeff_table_p_tlT3 f 3
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_4 (f : ℚ) :
 (p_tlT3 f).coeff 4 = 0 := by
 have h := bridge_coeff_table_p_tlT3 f 4
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_5 (f : ℚ) :
 (p_tlT3 f).coeff 5 = ((24 * f ^ 5) + ((-6) * f ^ 4)) := by
 have h := bridge_coeff_table_p_tlT3 f 5
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_6 (f : ℚ) :
 (p_tlT3 f).coeff 6 = (((122 * f ^ 5) + ((-33) * f ^ 4)) + ((2 * f ^ 3) + ((-1) * f ^ 2))) := by
 have h := bridge_coeff_table_p_tlT3 f 6
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_7 (f : ℚ) :
 (p_tlT3 f).coeff 7 = (((-18) * f ^ 4) + ((12 * f ^ 3) + ((-6) * f ^ 2))) := by
 have h := bridge_coeff_table_p_tlT3 f 7
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_8 (f : ℚ) :
 (p_tlT3 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlT3 f 8
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_9 (f : ℚ) :
 (p_tlT3 f).coeff 9 = 1 := by
 have h := bridge_coeff_table_p_tlT3 f 9
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_10 (f : ℚ) :
 (p_tlT3 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlT3 f 10
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_11 (f : ℚ) :
 (p_tlT3 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlT3 f 11
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_12 (f : ℚ) :
 (p_tlT3 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlT3 f 12
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_13 (f : ℚ) :
 (p_tlT3 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlT3 f 13
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_14 (f : ℚ) :
 (p_tlT3 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlT3 f 14
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_15 (f : ℚ) :
 (p_tlT3 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlT3 f 15
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlT3_16 (f : ℚ) :
 (p_tlT3 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlT3 f 16
 unfold c_tlT3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_0 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 0 = ((((1 * f ^ 115) + (((-5) * f ^ 114) + ((-829) * f ^ 113))) + ((23770 * f ^ 112) + (((-408650) * f ^ 111) + (5141254 * f ^ 110)))) + ((((-50891893) * f ^ 109) + ((356932878 * f ^ 108) + ((-1847343061) * f ^ 107))) + ((7607623005 * f ^ 106) + (((-26707161273) * f ^ 105) + (85159463731 * f ^ 104))))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 0
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_1 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 1 = ((((3 * f ^ 113) + ((-15) * f ^ 112)) + (((-2490) * f ^ 111) + ((71309 * f ^ 110) + ((-1223195) * f ^ 109)))) + (((15358951 * f ^ 108) + ((-151689161) * f ^ 107)) + ((1059629374 * f ^ 106) + (((-5442298802) * f ^ 105) + (22264790804 * f ^ 104))))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 1
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_2 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 2 = ((((3 * f ^ 111) + ((-21) * f ^ 110)) + (((-2478) * f ^ 109) + (76332 * f ^ 108))) + ((((-1350306) * f ^ 107) + (17403474 * f ^ 106)) + (((-175879480) * f ^ 105) + ((1284740596 * f ^ 104) + ((-6821611689) * f ^ 103))))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 2
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_3 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 3 = (((1 * f ^ 109) + (((-10) * f ^ 108) + ((-809) * f ^ 107))) + (((27930 * f ^ 106) + ((-522590) * f ^ 105)) + ((7052070 * f ^ 104) + ((-74459659) * f ^ 103)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 3
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_4 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 4 = (((-7) * f ^ 104) + (282 * f ^ 103)) := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 4
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_5 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 5 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 5
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_6 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 6 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 6
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_7 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 7 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 7
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_8 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 8
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_9 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 9
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_10 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 10
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_11 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 11
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_12 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 12
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_13 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 13
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_14 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 14
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_15 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 15
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c0_16 (f : ℚ) :
 (p_tlTTwoP2c0 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c0 f 16
 unfold c_tlTTwoP2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_0 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 0 = ((((-258396836695) * f ^ 103) + ((753824234407 * f ^ 102) + ((-2076175951107) * f ^ 101))) + (((5344626195319 * f ^ 100) + ((-13341886966972) * f ^ 99)) + ((35736498924345 * f ^ 98) + ((-113360751373416) * f ^ 97)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 0
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_1 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 1 = ((((-78022479453) * f ^ 103) + ((249527665499 * f ^ 102) + ((-760405328043) * f ^ 101))) + (((2220303677498 * f ^ 100) + ((-6090173727977) * f ^ 99)) + ((15578684402677 * f ^ 98) + ((-38743490080830) * f ^ 97)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 1
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_2 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 2 = (((28424199631 * f ^ 102) + (((-100649486805) * f ^ 101) + (323740508654 * f ^ 100))) + ((((-990658098553) * f ^ 99) + (2905458227542 * f ^ 98)) + (((-7989575857929) * f ^ 97) + (20365637305785 * f ^ 96)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 2
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_3 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 3 = (((585545195 * f ^ 102) + (((-3384761152) * f ^ 101) + (15190687123 * f ^ 100))) + ((((-57253032078) * f ^ 99) + (192856910887 * f ^ 98)) + (((-605509086952) * f ^ 97) + (1801648146343 * f ^ 96)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 3
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_4 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 4 = ((((-2201) * f ^ 102) + (((-41750) * f ^ 101) + (1312936 * f ^ 100))) + ((((-19978474) * f ^ 99) + (219760911 * f ^ 98)) + (((-1817035858) * f ^ 97) + (10787275950 * f ^ 96)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 4
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_5 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 5 = (((11 * f ^ 99) + ((-591) * f ^ 98)) + ((9393 * f ^ 97) + ((-32415) * f ^ 96))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 5
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_6 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 6 = ((-1) * f ^ 96) := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 6
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_7 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 7 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 7
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_8 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 8
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_9 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 9
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_10 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 10
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_11 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 11
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_12 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 12
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_13 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 13
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_14 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 14
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_15 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 15
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c1_16 (f : ℚ) :
 (p_tlTTwoP2c1 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c1 f 16
 unfold c_tlTTwoP2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_0 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 0 = (((415191612406331 * f ^ 96) + (((-1577917700272925) * f ^ 95) + (5763393877747096 * f ^ 94))) + (((-19596261022406892) * f ^ 93) + ((61433980770334024 * f ^ 92) + ((-177371668663796332) * f ^ 91)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 0
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_1 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 1 = (((103995721117736 * f ^ 96) + (((-331427650005353) * f ^ 95) + (1215755691197273 * f ^ 94))) + (((-4613384507114777) * f ^ 93) + ((16807309186725744 * f ^ 92) + ((-56992968976871498) * f ^ 91)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 1
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_2 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 2 = ((((-50025661880407) * f ^ 95) + (131895731664876 * f ^ 94)) + (((-415445020381647) * f ^ 93) + ((1523839073573835 * f ^ 92) + ((-5816788235498669) * f ^ 91)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 2
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_3 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 3 = ((((-5029530918302) * f ^ 95) + (13033607634246 * f ^ 94)) + (((-32055638061415) * f ^ 93) + ((81190740409046 * f ^ 92) + ((-237869618436277) * f ^ 91)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 3
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_4 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 4 = ((((-46919028201) * f ^ 95) + (160483699921 * f ^ 94)) + (((-460874696133) * f ^ 93) + ((1185786211091 * f ^ 92) + ((-2911079965122) * f ^ 91)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 4
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_5 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 5 = ((((-875977) * f ^ 95) + (18687888 * f ^ 94)) + (((-225792916) * f ^ 93) + ((2005856553 * f ^ 92) + ((-12429738957) * f ^ 91)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 5
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_6 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 6 = (((1 * f ^ 95) + ((845 * f ^ 94) + ((-19989) * f ^ 93))) + ((302565 * f ^ 92) + (((-3452479) * f ^ 91) + (31228385 * f ^ 90)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 6
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_7 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 7 = ((7 * f ^ 91) + ((-214) * f ^ 90)) := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 7
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_8 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 8
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_9 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 9
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_10 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 10
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_11 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 11
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_12 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 12
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_13 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 13
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_14 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 14
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_15 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 15
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c2_16 (f : ℚ) :
 (p_tlTTwoP2c2 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c2 f 16
 unfold c_tlTTwoP2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_0 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 0 = (((472556555697873534 * f ^ 90) + ((-1165546598456241377) * f ^ 89)) + ((2671573947285537757 * f ^ 88) + (((-5713393491738612074) * f ^ 87) + (11444416813354310192 * f ^ 86)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 0
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_1 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 1 = (((178203142245543204 * f ^ 90) + ((-513230368713291405) * f ^ 89)) + ((1364322268218084938 * f ^ 88) + (((-3358957177528283092) * f ^ 87) + (7689278234554834744 * f ^ 86)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 1
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_2 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 2 = (((21339852443738823 * f ^ 90) + ((-72818099204960497) * f ^ 89)) + ((228837346458404108 * f ^ 88) + (((-661479422365034158) * f ^ 87) + (1762465226084445024 * f ^ 86)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 2
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_3 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 3 = (((829905286294247 * f ^ 90) + ((-3143159554378529) * f ^ 89)) + ((11731489794709317 * f ^ 88) + (((-41126105789207951) * f ^ 87) + (133167130115383010 * f ^ 86)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 3
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_4 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 4 = (((6960806709475 * f ^ 90) + ((-15993447011398) * f ^ 89)) + ((36356297442781 * f ^ 88) + (((-94237267746490) * f ^ 87) + (317554456868410 * f ^ 86)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 4
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_5 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 5 = (((52923694011 * f ^ 90) + ((-168419761884) * f ^ 89)) + ((430173043713 * f ^ 88) + (((-950335415039) * f ^ 87) + (2010048393930 * f ^ 86)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 5
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_6 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 6 = ((((-175959289) * f ^ 89) + (708233431 * f ^ 88)) + (((-2986550151) * f ^ 87) + (13157702261 * f ^ 86))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 6
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_7 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 7 = (((37 * f ^ 89) + (44963 * f ^ 88)) + (((-806556) * f ^ 87) + (9364438 * f ^ 86))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 7
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_8 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 8 = (((-9) * f ^ 86) + (447 * f ^ 85)) := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 8
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_9 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 9
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_10 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 10
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_11 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 11
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_12 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 12
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_13 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 13
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_14 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 14
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_15 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 15
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c3_16 (f : ℚ) :
 (p_tlTTwoP2c3 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c3 f 16
 unfold c_tlTTwoP2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_0 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 0 = ((((-21548705638879864438) * f ^ 85) + (38260424328030888917 * f ^ 84)) + (((-64230582183689975399) * f ^ 83) + (102174531610394321809 * f ^ 82))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 0
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_1 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 1 = ((((-16433274012389456499) * f ^ 85) + (32916845800545982880 * f ^ 84)) + (((-62018543130043631754) * f ^ 83) + (110254400242060738860 * f ^ 82))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 1
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_2 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 2 = ((((-4343893936733292675) * f ^ 85) + (9944921546993735630 * f ^ 84)) + (((-21240260544684326619) * f ^ 83) + (42496612244992156693 * f ^ 82))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 2
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_3 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 3 = ((((-396785110899643826) * f ^ 85) + (1089120343285445779 * f ^ 84)) + (((-2762386345849091476) * f ^ 83) + (6499159552244972218 * f ^ 82))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 3
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_4 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 4 = ((((-1260311688832998) * f ^ 85) + (4993540940936685 * f ^ 84)) + (((-18336998810182906) * f ^ 83) + ((61361586293755572 * f ^ 82) + ((-187200107985479419) * f ^ 81)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 4
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_5 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 5 = ((((-4267693910225) * f ^ 85) + (8975955888157 * f ^ 84)) + (((-20162689266783) * f ^ 83) + ((61398356984653 * f ^ 82) + ((-255318682186617) * f ^ 81)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 5
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_6 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 6 = ((((-47656050344) * f ^ 85) + (137633234874 * f ^ 84)) + (((-316456980810) * f ^ 83) + ((612976010379 * f ^ 82) + ((-1206078312424) * f ^ 81)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 6
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_7 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 7 = ((((-83327829) * f ^ 85) + (490428609 * f ^ 84)) + (((-1613773818) * f ^ 83) + ((4106969773 * f ^ 82) + ((-10120745315) * f ^ 81)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 7
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_8 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 8 = ((((-5266) * f ^ 84) + (22329 * f ^ 83)) + ((20424 * f ^ 82) + ((-1687067) * f ^ 81))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 8
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_9 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 9
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_10 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 10
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_11 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 11
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_12 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 12
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_13 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 13
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_14 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 14
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_15 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 15
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c4_16 (f : ℚ) :
 (p_tlTTwoP2c4 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c4 f 16
 unfold c_tlTTwoP2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_0 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 0 = ((((-154272955387357626437) * f ^ 81) + (221377146187595228522 * f ^ 80)) + (((-302173994187634374238) * f ^ 79) + ((392562723311368246182 * f ^ 78) + ((-485533446465052688898) * f ^ 77)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 0
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_1 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 1 = ((((-185434291221588381189) * f ^ 81) + (295691219612513053226 * f ^ 80)) + (((-447789593820085727924) * f ^ 79) + ((644834971791572421958 * f ^ 78) + ((-883805306107443117938) * f ^ 77)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 1
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_2 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 2 = ((((-79950596008315478163) * f ^ 81) + (141901118389333792812 * f ^ 80)) + (((-238253154167054829513) * f ^ 79) + ((379266957445615023186 * f ^ 78) + ((-573404812690394401949) * f ^ 77)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 2
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_3 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 3 = ((((-14242434072786006170) * f ^ 81) + (29189509794129305811 * f ^ 80)) + (((-56159485188745754636) * f ^ 79) + ((101771937750907956790 * f ^ 78) + ((-174213430269566045936) * f ^ 77)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 3
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_4 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 4 = (((522729176525548773 * f ^ 80) + ((-1341853561427013004) * f ^ 79)) + ((3180514720610502807 * f ^ 78) + ((-6991442210486776982) * f ^ 77))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 4
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_5 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 5 = (((1111855974612870 * f ^ 80) + ((-4402908546151022) * f ^ 79)) + ((15462932920334910 * f ^ 78) + ((-48489758911942820) * f ^ 77))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 5
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_6 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 6 = (((3017386269890 * f ^ 80) + ((-10041727208924) * f ^ 79)) + ((38907416322860 * f ^ 78) + ((-154793832800883) * f ^ 77))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 6
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_7 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 7 = (((23312570332 * f ^ 80) + ((-55456266484) * f ^ 79)) + ((109857386645 * f ^ 78) + ((-181377547896) * f ^ 77))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 7
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_8 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 8 = (((21431752 * f ^ 80) + ((-245603604) * f ^ 79)) + ((818248777 * f ^ 78) + ((-1648665761) * f ^ 77))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 8
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_9 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 9
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_10 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 10
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_11 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 11
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_12 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 12
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_13 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 13
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_14 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 14
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_15 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 15
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c5_16 (f : ℚ) :
 (p_tlTTwoP2c5 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c5 f 16
 unfold c_tlTTwoP2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_0 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 0 = (((571770648441000621474 * f ^ 76) + ((-641019783927002089174) * f ^ 75)) + ((683995356603049764416 * f ^ 74) + ((-694369604261210384947) * f ^ 73))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 0
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_1 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 1 = (((1153609092969125762362 * f ^ 76) + ((-1434508195445933743582) * f ^ 75)) + ((1699588172771332631159 * f ^ 74) + ((-1918468392562811549158) * f ^ 73))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 1
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_2 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 2 = (((824444717507382020596 * f ^ 76) + ((-1128402941731581873962) * f ^ 75)) + ((1471154197376149944463 * f ^ 74) + ((-1827783930073348638109) * f ^ 73))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 2
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_3 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 3 = (((282358710316891751158 * f ^ 76) + ((-434101102337376276341) * f ^ 75)) + ((633960509418967822184 * f ^ 74) + ((-880357505541367002438) * f ^ 73))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 3
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_4 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 4 = (((14314995062748413209 * f ^ 76) + ((-27411775300955103199) * f ^ 75)) + ((49270287834681858737 * f ^ 74) + ((-83383473369888617256) * f ^ 73))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 4
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_5 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 5 = (((137244016232586527 * f ^ 76) + ((-353877616661798029) * f ^ 75)) + ((837530977841844448 * f ^ 74) + (((-1830921848635286550) * f ^ 73) + (3717109996214320115 * f ^ 72)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 5
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_6 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 6 = (((586721735851425 * f ^ 76) + ((-2042943506682980) * f ^ 75)) + ((6448377536727008 * f ^ 74) + (((-18428842802805684) * f ^ 73) + (47895538629743517 * f ^ 72)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 6
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_7 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 7 = (((418705948073 * f ^ 76) + ((-1904007119388) * f ^ 75)) + ((9653039969705 * f ^ 74) + (((-42541971494813) * f ^ 73) + (162348244951694 * f ^ 72)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 7
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_8 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 8 = (((3083581250 * f ^ 76) + ((-3749030372) * f ^ 75)) + ((7355874705 * f ^ 74) + (((-13679505818) * f ^ 73) + (32154259137 * f ^ 72)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 8
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_9 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 9
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_10 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 10
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_11 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 11
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_12 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 12
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_13 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 13
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_14 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 14
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_15 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 15
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c6_16 (f : ℚ) :
 (p_tlTTwoP2c6 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c6 f 16
 unfold c_tlTTwoP2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_0 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 0 = (((670272416414860412687 * f ^ 72) + ((-614824377991610630935) * f ^ 71)) + ((535502593129505028241 * f ^ 70) + ((-442506482328977854455) * f ^ 69))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 0
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_1 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 1 = (((2062719751893872263348 * f ^ 72) + ((-2111749625488777967900) * f ^ 71)) + ((2057530264895063446439 * f ^ 70) + (((-1906709499124618076712) * f ^ 69) + (1679359882835101872815 * f ^ 68)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 1
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_2 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 2 = (((2164492567019219275009 * f ^ 72) + ((-2443250459696573744766) * f ^ 71)) + ((2628514035577599797818 * f ^ 70) + (((-2694468609389967899567) * f ^ 69) + (2630825218961588227128 * f ^ 68)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 2
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_3 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 3 = (((1163277639260925577039 * f ^ 72) + ((-1463249975427800326382) * f ^ 71)) + ((1752467676959126437328 * f ^ 70) + (((-1998401643780878974166) * f ^ 69) + (2169475833148844643703 * f ^ 68)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 3
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_4 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 4 = (((133202761926237919383 * f ^ 72) + ((-201247308282459528058) * f ^ 71)) + ((287972815900119073823 * f ^ 70) + (((-390662196605429316284) * f ^ 69) + (502729674055850761772 * f ^ 68)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 4
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_5 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 5 = ((((-7040743465242641336) * f ^ 71) + (12490836423663631642 * f ^ 70)) + (((-20820250475619392008) * f ^ 69) + (32686487449454164980 * f ^ 68))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 5
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_6 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 6 = ((((-113928492124003055) * f ^ 71) + (249723524273072631 * f ^ 70)) + (((-507615852084034540) * f ^ 69) + (962167229535967459 * f ^ 68))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 6
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_7 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 7 = ((((-547737152062699) * f ^ 71) + (1658018413485360 * f ^ 70)) + (((-4539583237477711) * f ^ 69) + (11304237666424274 * f ^ 68))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 7
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_8 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 8 = ((((-165669409458) * f ^ 71) + (1107305341548 * f ^ 70)) + (((-5959149843904) * f ^ 69) + (25216141875698 * f ^ 68))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 8
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_9 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 9
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_10 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 10
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_11 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 11
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_12 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 12
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_13 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 13
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_14 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 14
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_15 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 15
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c7_16 (f : ℚ) :
 (p_tlTTwoP2c7 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c7 f 16
 unfold c_tlTTwoP2c7 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_0 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 0 = (((346607311014502881760 * f ^ 68) + ((-257106216309311670157) * f ^ 67)) + ((180438009577059041926 * f ^ 66) + (((-119687476686911271961) * f ^ 65) + (74955590655909396895 * f ^ 64)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 0
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_1 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 1 = ((((-1404659268074238521023) * f ^ 67) + (1114760572503407235658 * f ^ 66)) + (((-838622396993928887031) * f ^ 65) + (597441681951403604343 * f ^ 64))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 1
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_2 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 2 = ((((-2445415724942859171099) * f ^ 67) + (2162700674735518227877 * f ^ 66)) + (((-1818547726966751481115) * f ^ 65) + (1452792239295275477436 * f ^ 64))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 2
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_3 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 3 = ((((-2241543898129251663428) * f ^ 67) + (2203390919975298699321 * f ^ 66)) + (((-2059566859907179503655) * f ^ 65) + (1829584840012800455450 * f ^ 64))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 3
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_4 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 4 = ((((-613852381631726423395) * f ^ 67) + (711193121633826728658 * f ^ 66)) + (((-781648652478468303191) * f ^ 65) + (814644706445485551171 * f ^ 64))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 4
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_5 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 5 = ((((-48422511328312195825) * f ^ 67) + (67781015408320820410 * f ^ 66)) + (((-89729070018089120570) * f ^ 65) + (112387530954968215498 * f ^ 64))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 5
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_6 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 6 = ((((-1708220310516220629) * f ^ 67) + (2850195805595601423 * f ^ 66)) + (((-4479829938615606841) * f ^ 65) + ((6643186927544425816 * f ^ 64) + ((-9303686176640537084) * f ^ 63)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 6
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_7 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 7 = ((((-25736814691782837) * f ^ 67) + (53875861717330918 * f ^ 66)) + (((-104298714851583218) * f ^ 65) + ((187766916561762820 * f ^ 64) + ((-315865617183751349) * f ^ 63)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 7
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_8 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 8 = ((((-87621104539658) * f ^ 67) + (259892335300453 * f ^ 66)) + (((-678566273167146) * f ^ 65) + ((1594005296243189 * f ^ 64) + ((-3418378008141225) * f ^ 63)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 8
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_9 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 9
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_10 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 10
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_11 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 11
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_12 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 12
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_13 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 13
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_14 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 14
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_15 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 15
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c8_16 (f : ℚ) :
 (p_tlTTwoP2c8 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c8 f 16
 unfold c_tlTTwoP2c8 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_0 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 0 = ((((-44265443735586810945) * f ^ 63) + (24616049174779522198 * f ^ 62)) + (((-12869106796197813364) * f ^ 61) + (6312848719787671167 * f ^ 60))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 0
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_1 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 1 = ((((-402638637619401595039) * f ^ 63) + (256412482160772598212 * f ^ 62)) + (((-154108780151125919915) * f ^ 61) + (87290095937105907427 * f ^ 60))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 1
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_2 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 2 = ((((-1101704739481770620743) * f ^ 63) + (792333633661605898611 * f ^ 62)) + (((-539874429991246516114) * f ^ 61) + ((348124902395009681955 * f ^ 60) + ((-212175173148649091663) * f ^ 59)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 2
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_3 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 3 = ((((-1543645177518740553024) * f ^ 63) + (1236148220712655647462 * f ^ 62)) + (((-938907645723175118414) * f ^ 61) + ((675922578607756974359 * f ^ 60) + ((-460858098759452552641) * f ^ 59)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 3
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_4 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 4 = ((((-804684933360502231463) * f ^ 63) + (752825738695092437668 * f ^ 62)) + (((-666549475979871314153) * f ^ 61) + ((558033805375380501772 * f ^ 60) + ((-441351553701623166692) * f ^ 59)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 4
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_5 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 5 = ((((-133196050316526814713) * f ^ 63) + (149329079809629651469 * f ^ 62)) + (((-158294669516275949495) * f ^ 61) + ((158550728754325073315 * f ^ 60) + ((-149930759098351560296) * f ^ 59)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 5
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_6 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 6 = (((12313383661008926298 * f ^ 62) + ((-15406153706950728611) * f ^ 61)) + ((18222656904166946445 * f ^ 60) + ((-20369377044940855129) * f ^ 59))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 6
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_7 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 7 = (((498371513552116282 * f ^ 62) + ((-739373586740276388) * f ^ 61)) + ((1032857369215655579 * f ^ 60) + ((-1359382961013420154) * f ^ 59))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 7
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_8 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 8 = (((6754105372962131 * f ^ 62) + ((-12362761517239780) * f ^ 61)) + ((21042055515737203 * f ^ 60) + ((-33411993264346225) * f ^ 59))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 8
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_9 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 9
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_10 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 10
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_11 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 11
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_12 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 12
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_13 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 13
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_14 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 14
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_15 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 15
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c9_16 (f : ℚ) :
 (p_tlTTwoP2c9 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c9 f 16
 unfold c_tlTTwoP2c9 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_0 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 0 = ((((-2899389399906948690) * f ^ 59) + (1243771580076979352 * f ^ 58)) + (((-497010613727176817) * f ^ 57) + ((184452761292077967 * f ^ 56) + ((-63358396649634398) * f ^ 55)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 0
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_1 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 1 = ((((-46519757758273455038) * f ^ 59) + (23281652384208436274 * f ^ 58)) + (((-10917909665937913043) * f ^ 57) + ((4785618193909083305 * f ^ 56) + ((-1955297705980778285) * f ^ 55)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 1
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_2 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 2 = (((122055494096548173283 * f ^ 58) + ((-66162939503950555360) * f ^ 57)) + ((33731932905304859309 * f ^ 56) + ((-16138988016821144344) * f ^ 55))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 2
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_3 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 3 = (((297353189289749557771 * f ^ 58) + ((-181382672825848439147) * f ^ 57)) + ((104482734969132306212 * f ^ 56) + ((-56759168288018580190) * f ^ 55))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 3
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_4 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 4 = (((329473310450842214934 * f ^ 58) + ((-231956486072010169493) * f ^ 57)) + ((153886186448250339878 * f ^ 56) + ((-96126346119437057478) * f ^ 55))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 4
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_5 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 5 = (((133720788714594362243 * f ^ 58) + ((-112352897592665693279) * f ^ 57)) + ((88815613238271779339 * f ^ 56) + ((-65971277036330943254) * f ^ 55))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 5
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_6 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 6 = (((21502962750236684832 * f ^ 58) + ((-21418127293929223302) * f ^ 57)) + ((20108288784929055780 * f ^ 56) + ((-17773243072615171064) * f ^ 55))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 6
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_7 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 7 = (((1685880948500338658 * f ^ 58) + ((-1969925992782315213) * f ^ 57)) + ((2168030642110225310 * f ^ 56) + (((-2245884050580970081) * f ^ 55) + (2187673809657109285 * f ^ 54)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 7
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_8 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 8 = (((49642029307505807 * f ^ 58) + ((-69178768814760887) * f ^ 57)) + ((90537762618795090 * f ^ 56) + (((-111293547320009380) * f ^ 55) + (128422244525654569 * f ^ 54)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 8
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_9 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 9
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_10 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 10
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_11 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 11
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_12 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 12
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_13 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 13
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_14 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 14
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_15 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 15
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c10_16 (f : ℚ) :
 (p_tlTTwoP2c10 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c10 f 16
 unfold c_tlTTwoP2c10 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_0 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 0 = (((20058746279887337 * f ^ 54) + ((-5821570687586581) * f ^ 53)) + ((1537805736570437 * f ^ 52) + ((-366334363559961) * f ^ 51))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 0
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_1 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 1 = (((742395612620359532 * f ^ 54) + ((-261036155191797878) * f ^ 53)) + ((84650193103163721 * f ^ 52) + ((-25187127359299952) * f ^ 51))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 1
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_2 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 2 = (((7227981225624416994 * f ^ 54) + ((-3021466577922433284) * f ^ 53)) + ((1175135620581987462 * f ^ 52) + ((-423710413821121436) * f ^ 51))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 2
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_3 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 3 = (((29032299616451622330 * f ^ 54) + ((-13956160710930485923) * f ^ 53)) + ((6291074617125562577 * f ^ 52) + (((-2652292227025763421) * f ^ 51) + (1042627642015072364 * f ^ 50)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 3
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_4 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 4 = (((56483704403150718620 * f ^ 54) + ((-31184810558871386997) * f ^ 53)) + ((16154997865426469855 * f ^ 52) + (((-7840265899412653429) * f ^ 51) + (3558329543966958495 * f ^ 50)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 4
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_5 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 5 = (((45990377277620705259 * f ^ 54) + ((-30058545136317865845) * f ^ 53)) + ((18399735761913835812 * f ^ 52) + (((-10536048642338507002) * f ^ 51) + (5635052958466543526 * f ^ 50)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 5
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_6 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 6 = (((14769116925761515738 * f ^ 54) + ((-11519412343504513329) * f ^ 53)) + ((8418196306308595395 * f ^ 52) + (((-5754010048473868847) * f ^ 51) + (3673104950282040215 * f ^ 50)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 6
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_7 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 7 = ((((-2001329702518877415) * f ^ 53) + (1717298620487901991 * f ^ 52)) + (((-1380442676555284845) * f ^ 51) + (1038063620535585669 * f ^ 50))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 7
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_8 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 8 = ((((-138982934385497958) * f ^ 53) + (140932233924683545 * f ^ 52)) + (((-133723043161690803) * f ^ 51) + (118510654442690335 * f ^ 50))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 8
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_9 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 9
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_10 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 10
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_11 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 11
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_12 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 12
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_13 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 13
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_14 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 14
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_15 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 15
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c11_16 (f : ℚ) :
 (p_tlTTwoP2c11 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c11 f 16
 unfold c_tlTTwoP2c11 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_0 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 0 = (((77873671160403 * f ^ 50) + ((-14639663187854) * f ^ 49)) + ((2426933590512 * f ^ 48) + (((-355690165598) * f ^ 47) + (45226730365 * f ^ 46)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 0
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_1 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 1 = (((6829411834234435 * f ^ 50) + ((-1672124300102025) * f ^ 49)) + ((365525205963776 * f ^ 48) + (((-70548954507714) * f ^ 47) + (11958301669266 * f ^ 46)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 1
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_2 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 2 = (((141048933189230276 * f ^ 50) + ((-43134804138569062) * f ^ 49)) + ((12040806342989145 * f ^ 48) + (((-3041234151041103) * f ^ 47) + (686896623054672 * f ^ 46)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 2
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_3 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 3 = ((((-380810335673829124) * f ^ 49) + (128694225269394776 * f ^ 48)) + (((-40043743063731042) * f ^ 47) + (11402834770065188 * f ^ 46))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 3
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_4 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 4 = ((((-1507237820601360068) * f ^ 49) + (594465417637693313 * f ^ 48)) + (((-217708995477873108) * f ^ 47) + (73780606157979923 * f ^ 46))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 4
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_5 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 5 = ((((-2809601645816575574) * f ^ 49) + (1303111733929773992 * f ^ 48)) + (((-560941074380133919) * f ^ 47) + (223571501682310828 * f ^ 46))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 5
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_6 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 6 = ((((-2186906224147282386) * f ^ 49) + (1212569842649709597 * f ^ 48)) + (((-624827212382371869) * f ^ 47) + (298396002552748122 * f ^ 46))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 6
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_7 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 7 = ((((-728966789381731595) * f ^ 49) + (477061869951449637 * f ^ 48)) + (((-290371292432369398) * f ^ 47) + (164106100912878113 * f ^ 46))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 7
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_8 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 8 = ((((-97910013187077701) * f ^ 49) + (75284802859933069 * f ^ 48)) + (((-53815564572339677) * f ^ 47) + ((35712632625189083 * f ^ 46) + ((-21945960475225253) * f ^ 45)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 8
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_9 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 9
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_10 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 10
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_11 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 11
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_12 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 12
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_13 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 13
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_14 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 14
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_15 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 15
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c12_16 (f : ℚ) :
 (p_tlTTwoP2c12 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c12 f 16
 unfold c_tlTTwoP2c12 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_0 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 0 = ((((-4476439982) * f ^ 45) + (250966612 * f ^ 44)) + (((-2271373) * f ^ 43) + (575119 * f ^ 42))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 0
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_1 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 1 = ((((-1788851196359) * f ^ 45) + (234986532834 * f ^ 44)) + (((-24718089123) * f ^ 43) + (1501879407 * f ^ 42))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 1
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_2 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 2 = ((((-136863547354771) * f ^ 45) + (23826238161992 * f ^ 44)) + (((-3640151428446) * f ^ 43) + (493692167473 * f ^ 42))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 2
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_3 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 3 = ((((-2948395105274309) * f ^ 45) + (684621615553368 * f ^ 44)) + (((-140637998560079) * f ^ 43) + (25162863489690 * f ^ 42))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 3
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_4 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 4 = ((((-23034552638460633) * f ^ 45) + (6586924196757312 * f ^ 44)) + (((-1713547500314969) * f ^ 43) + ((402116482134191 * f ^ 42) + ((-84109650421891) * f ^ 41)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 4
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_5 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 5 = ((((-82294873356235627) * f ^ 45) + (27899569677227120 * f ^ 44)) + (((-8680874883488001) * f ^ 43) + ((2464536568143886 * f ^ 42) + ((-633448408709088) * f ^ 41)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 5
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_6 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 6 = ((((-131645859797039552) * f ^ 45) + (53473554284031928 * f ^ 44)) + (((-19924229836463630) * f ^ 43) + ((6783741555166030 * f ^ 42) + ((-2104496965676058) * f ^ 41)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 6
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_7 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 7 = ((((-85976674428122833) * f ^ 45) + (41662729736699952 * f ^ 44)) + (((-18606309408012903) * f ^ 43) + ((7626044204953213 * f ^ 42) + ((-2855834973947762) * f ^ 41)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 7
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_8 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 8 = (((12448771616964639 * f ^ 44) + ((-6498051387504862) * f ^ 43)) + ((3116067196848309 * f ^ 42) + ((-1369437177714264) * f ^ 41))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 8
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_9 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 9
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_10 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 10
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_11 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 11
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_12 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 12
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_13 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 13
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_14 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 14
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_15 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 15
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c13_16 (f : ℚ) :
 (p_tlTTwoP2c13 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c13 f 16
 unfold c_tlTTwoP2c13 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_0 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 0 = ((-21839) * f ^ 41) := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 0
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_1 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 1 = (((-8952948) * f ^ 41) + ((3254163 * f ^ 40) + ((-131034) * f ^ 39))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 1
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_2 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 2 = ((((-55742381822) * f ^ 41) + (3767723632 * f ^ 40)) + (((-10124739) * f ^ 39) + ((7578513 * f ^ 38) + ((-327585) * f ^ 37)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 2
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_3 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 3 = ((((-3909776806637) * f ^ 41) + ((540629246826 * f ^ 40) + ((-65530467624) * f ^ 39))) + ((5091875355 * f ^ 38) + ((2221418 * f ^ 37) + (9296641 * f ^ 36)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 3
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_4 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 4 = (((15396127548551 * f ^ 40) + ((-2420268817504) * f ^ 39)) + ((331924870524 * f ^ 38) + (((-42126649263) * f ^ 37) + (3928280889 * f ^ 36)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 4
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_5 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 5 = (((146236992632786 * f ^ 40) + ((-30188884898048) * f ^ 39)) + ((5543408425774 * f ^ 38) + (((-880311681916) * f ^ 37) + (115421521170 * f ^ 36)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 5
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_6 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 6 = (((591874493190280 * f ^ 40) + ((-149388320644397) * f ^ 39)) + ((33280566885729 * f ^ 38) + (((-6469734044198) * f ^ 37) + (1121570597343 * f ^ 36)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 6
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_7 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 7 = (((970072231174595 * f ^ 40) + ((-297270171038240) * f ^ 39)) + ((81851550536370 * f ^ 38) + (((-20143966580848) * f ^ 37) + (4343456254230 * f ^ 36)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 7
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_8 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 8 = (((548419523200601 * f ^ 40) + ((-199607425993564) * f ^ 39)) + ((65446425111550 * f ^ 38) + (((-19066705406709) * f ^ 37) + (4853909131134 * f ^ 36)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 8
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_9 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 9
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_10 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 10
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_11 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 11
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_12 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 12
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_13 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 13
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_14 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 14
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_15 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 15
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c14_16 (f : ℚ) :
 (p_tlTTwoP2c14 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c14 f 16
 unfold c_tlTTwoP2c14 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_0 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 0 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 0
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_1 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 1 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 1
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_2 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 2 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 2
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_3 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 3 = ((-436780) * f ^ 35) := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 3
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_4 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 4 = ((11715090 * f ^ 35) + ((6333690 * f ^ 34) + ((-327585) * f ^ 33))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 4
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_5 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 5 = ((((-13897293008) * f ^ 35) + (1657608302 * f ^ 34)) + ((7033725 * f ^ 33) + ((2271408 * f ^ 32) + ((-131034) * f ^ 31)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 5
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_6 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 6 = ((((-178733150974) * f ^ 35) + ((22488636358 * f ^ 34) + ((-1791575376) * f ^ 33))) + (((313483448 * f ^ 32) + (613470 * f ^ 31)) + ((334890 * f ^ 30) + ((-21839) * f ^ 29)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 6
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_7 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 7 = ((((-780551001430) * f ^ 35) + ((112689920441 * f ^ 34) + ((-16059803030) * f ^ 33))) + (((2376110001 * f ^ 32) + (7245357 * f ^ 31)) + ((9069678 * f ^ 30) + ((-369747) * f ^ 29)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 7
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_8 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 8 = (((((-1074952341794) * f ^ 35) + (213090638967 * f ^ 34)) + (((-37870322789) * f ^ 33) + (4512795720 * f ^ 32))) + ((((-139700437) * f ^ 31) + (76317803 * f ^ 30)) + (((-1383243) * f ^ 29) + ((-21839) * f ^ 28)))) := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 8
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_9 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 9
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_10 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 10
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_11 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 11
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_12 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 12
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_13 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 13
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_14 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 14
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_15 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 15
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoP2c15_16 (f : ℚ) :
 (p_tlTTwoP2c15 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoP2c15 f 16
 unfold c_tlTTwoP2c15 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_0 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 0 = ((((((-1) * f ^ 82) + ((-8) * f ^ 81)) + ((809 * f ^ 80) + ((-12939) * f ^ 79))) + (((170749 * f ^ 78) + ((-1538783) * f ^ 77)) + ((10985057 * f ^ 76) + (((-6894256) * f ^ 75) + (51423322 * f ^ 74))))) + (((((-142317091) * f ^ 73) + (361566152 * f ^ 72)) + (((-1632781403) * f ^ 71) + (1635414805 * f ^ 70))) + ((((-2316965676) * f ^ 69) + (9897044228 * f ^ 68)) + (((-60942427626) * f ^ 67) + ((279219549693 * f ^ 66) + ((-1133180133749) * f ^ 65)))))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 0
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_1 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 1 = ((((7 * f ^ 77) + (((-144) * f ^ 76) + ((-1447) * f ^ 75))) + ((31283 * f ^ 74) + (((-385623) * f ^ 73) + (3389017 * f ^ 72)))) + ((((-23941584) * f ^ 71) + ((23942484 * f ^ 70) + ((-23571530) * f ^ 69))) + (((19124089 * f ^ 68) + ((-105497515) * f ^ 67)) + ((642917972 * f ^ 66) + (15810349 * f ^ 65))))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 1
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_2 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 2 = ((((-11) * f ^ 72) + ((303 * f ^ 71) + (423 * f ^ 70))) + ((((-14857) * f ^ 69) + (177534 * f ^ 68)) + (((-1501450) * f ^ 67) + (10273541 * f ^ 66)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 2
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_3 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 3 = ((5 * f ^ 67) + ((-148) * f ^ 66)) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 3
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_4 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 4 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 4
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_5 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 5 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 5
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_6 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 6 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 6
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_7 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 7 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 7
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_8 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 8
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_9 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 9
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_10 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 10
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_11 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 11
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_12 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 12
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_13 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 13
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_14 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 14
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_15 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 15
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c0_16 (f : ℚ) :
 (p_tlTTwoQ2c0 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c0 f 16
 unfold c_tlTTwoQ2c0 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_0 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 0 = ((((4136537314044 * f ^ 64) + (((-13410479699764) * f ^ 63) + (38285427900766 * f ^ 62))) + (((-96378978031631) * f ^ 61) + ((216283401080341 * f ^ 60) + ((-438821931240276) * f ^ 59)))) + (((815080592967433 * f ^ 58) + (((-1399324335503107) * f ^ 57) + (2233033928850146 * f ^ 56))) + (((-3322871901243647) * f ^ 55) + ((4620112739784857 * f ^ 54) + ((-6007748925058489) * f ^ 53))))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 0
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_1 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 1 = ((((247878935 * f ^ 64) + (((-6478192022) * f ^ 63) + (50770534784 * f ^ 62))) + (((-238984846954) * f ^ 61) + ((845134436275 * f ^ 60) + ((-2462164019593) * f ^ 59)))) + (((6210736904912 * f ^ 58) + (((-14033221410561) * f ^ 57) + (28862663504082 * f ^ 56))) + ((((-54546153739834) * f ^ 55) + (95141416095752 * f ^ 54)) + (((-153222346242522) * f ^ 53) + (228244471450597 * f ^ 52))))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 1
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_2 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 2 = (((((-15810349) * f ^ 61) + (163190139 * f ^ 60)) + (((-658045459) * f ^ 59) + ((3807220456 * f ^ 58) + ((-23944074110) * f ^ 57)))) + (((104785496684 * f ^ 56) + ((-344341306749) * f ^ 55)) + ((901402465261 * f ^ 54) + (((-1966976989630) * f ^ 53) + (3764014335251 * f ^ 52))))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 2
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_3 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 3 = (((31620698 * f ^ 56) + ((-468673419) * f ^ 55)) + ((2263060652 * f ^ 54) + (((-7202954516) * f ^ 53) + (20069008871 * f ^ 52)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 3
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_4 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 4 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 4
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_5 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 5 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 5
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_6 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 6 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 6
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_7 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 7 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 7
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_8 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 8
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_9 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 9
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_10 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 10
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_11 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 11
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_12 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 12
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_13 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 13
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_14 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 14
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_15 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 15
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c1_16 (f : ℚ) :
 (p_tlTTwoQ2c1 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c1 f 16
 unfold c_tlTTwoQ2c1 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_0 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 0 = ((((7307574960142833 * f ^ 52) + ((-8306872885229085) * f ^ 51)) + ((8813290000806497 * f ^ 50) + ((-8718641921156694) * f ^ 49))) + (((8030587429457448 * f ^ 48) + ((-6871837831078179) * f ^ 47)) + ((5442624144415357 * f ^ 46) + ((-3975487552135571) * f ^ 45)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 0
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_1 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 1 = ((((-315050653872006) * f ^ 51) + ((404532873583046 * f ^ 50) + ((-484812538389856) * f ^ 49))) + (((541362323121063 * f ^ 48) + ((-561283502654684) * f ^ 47)) + ((537761509341692 * f ^ 46) + ((-475710413131786) * f ^ 45)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 1
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_2 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 2 = ((((-6518628593628) * f ^ 51) + ((10497102189005 * f ^ 50) + ((-15839118705093) * f ^ 49))) + (((22111584439097 * f ^ 48) + ((-28381957836867) * f ^ 47)) + ((33312971154352 * f ^ 46) + ((-36094062853633) * f ^ 45)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 2
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_3 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 3 = ((((-49696757631) * f ^ 51) + ((115980783327 * f ^ 50) + ((-245501024967) * f ^ 49))) + (((449595832824 * f ^ 48) + ((-732563218052) * f ^ 47)) + ((1066992131942 * f ^ 46) + ((-1451469847950) * f ^ 45)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 3
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_4 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 4 = (((15810349 * f ^ 51) + ((184637539 * f ^ 50) + ((-1145568162) * f ^ 49))) + (((3328158933 * f ^ 48) + ((-7774445907) * f ^ 47)) + ((14149803518 * f ^ 46) + ((-24699777345) * f ^ 45)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 4
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_5 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 5 = ((((-15810349) * f ^ 47) + (20896998 * f ^ 46)) + (((-74713752) * f ^ 45) + (225009039 * f ^ 44))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 5
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_6 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 6 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 6
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_7 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 7 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 7
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_8 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 8
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_9 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 9
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_10 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 10
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_11 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 11
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_12 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 12
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_13 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 13
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_14 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 14
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_15 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 15
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c2_16 (f : ℚ) :
 (p_tlTTwoQ2c2 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c2 f 16
 unfold c_tlTTwoQ2c2 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_0 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 0 = (((2674966278081024 * f ^ 44) + (((-1657508306939031) * f ^ 43) + (945290408734641 * f ^ 42))) + (((-493489772302527) * f ^ 41) + ((234255070987109 * f ^ 40) + ((-101147970992316) * f ^ 39)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 0
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_1 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 1 = (((389089595408636 * f ^ 44) + (((-292842837467488) * f ^ 43) + (201652355076377 * f ^ 42))) + (((-125999766448398) * f ^ 41) + ((71610167536106 * f ^ 40) + ((-37327721973027) * f ^ 39)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 1
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_2 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 2 = (((36281374858459 * f ^ 44) + (((-33368895215529) * f ^ 43) + (28063618503960 * f ^ 42))) + (((-21448092857846) * f ^ 41) + ((15097304248601 * f ^ 40) + ((-9728104277583) * f ^ 39)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 2
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_3 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 3 = (((1850088573820 * f ^ 44) + (((-2129810567921) * f ^ 43) + (2290139469548 * f ^ 42))) + (((-2228398954332) * f ^ 41) + ((2005464417310 * f ^ 40) + ((-1603345898592) * f ^ 39)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 3
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_4 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 4 = (((40380590816 * f ^ 44) + (((-56234983007) * f ^ 43) + (82038540893 * f ^ 42))) + (((-105529685919) * f ^ 41) + ((125912335877 * f ^ 40) + ((-127513944712) * f ^ 39)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 4
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_5 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 5 = ((((-373887556) * f ^ 43) + (1490092613 * f ^ 42)) + (((-2862571621) * f ^ 41) + ((4528452080 * f ^ 40) + ((-5362076598) * f ^ 39)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 5
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_6 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 6 = (((31620698 * f ^ 42) + ((-73414694) * f ^ 41)) + ((127980104 * f ^ 40) + (((-168029912) * f ^ 39) + (186238642 * f ^ 38)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 6
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_7 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 7 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 7
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_8 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 8
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_9 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 9
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_10 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 10
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_11 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 11
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_12 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 12
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_13 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 13
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_14 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 14
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_15 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 15
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c3_16 (f : ℚ) :
 (p_tlTTwoQ2c3 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c3 f 16
 unfold c_tlTTwoQ2c3 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_0 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 0 = (((39293742234995 * f ^ 38) + ((-13682175005483) * f ^ 37)) + ((4262741971852 * f ^ 36) + (((-1184906476359) * f ^ 35) + (286866812850 * f ^ 34)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 0
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_1 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 1 = (((17513085112372 * f ^ 38) + ((-7443504123398) * f ^ 37)) + ((2829794802923 * f ^ 36) + (((-945252916112) * f ^ 35) + (271456786117 * f ^ 34)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 1
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_2 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 2 = (((5491622387397 * f ^ 38) + ((-2843493084813) * f ^ 37)) + ((1306257320613 * f ^ 36) + (((-533973221851) * f ^ 35) + (194739370348 * f ^ 34)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 2
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_3 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 3 = (((1081584410739 * f ^ 38) + ((-736784328075) * f ^ 37)) + ((425178520550 * f ^ 36) + (((-220406730656) * f ^ 35) + (101183805775 * f ^ 34)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 3
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_4 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 4 = (((105402155345 * f ^ 38) + ((-118183798642) * f ^ 37)) + ((86331488586 * f ^ 36) + (((-55902084750) * f ^ 35) + (31987176874 * f ^ 34)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 4
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_5 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 5 = (((4853238477 * f ^ 38) + ((-10117269527) * f ^ 37)) + ((9510491472 * f ^ 36) + (((-8095397567) * f ^ 35) + (6168015493 * f ^ 34)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 5
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_6 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 6 = ((((-701050160) * f ^ 37) + (836516098 * f ^ 36)) + (((-927071516) * f ^ 35) + ((927522561 * f ^ 34) + ((-821371971) * f ^ 33)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 6
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_7 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 7 = ((((-15810349) * f ^ 37) + (20896998 * f ^ 36)) + (((-27282705) * f ^ 35) + ((35835253 * f ^ 34) + ((-45811712) * f ^ 33)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 7
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_8 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 8
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_9 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 9
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_10 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 10
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_11 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 11
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_12 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 12
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_13 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 13
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_14 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 14
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_15 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 15
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c4_16 (f : ℚ) :
 (p_tlTTwoQ2c4 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c4 f 16
 unfold c_tlTTwoQ2c4 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_0 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 0 = ((((-56221859529) * f ^ 33) + (8150322368 * f ^ 32)) + (((-1220018611) * f ^ 31) + ((262221609 * f ^ 30) + (3348859 * f ^ 29)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 0
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_1 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 1 = ((((-66779050157) * f ^ 33) + (14840992549 * f ^ 32)) + (((-3116484473) * f ^ 31) + ((419092269 * f ^ 30) + (11330373 * f ^ 29)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 1
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_2 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 2 = ((((-63383459733) * f ^ 33) + (17864948810 * f ^ 32)) + (((-3939494564) * f ^ 31) + ((558444847 * f ^ 30) + ((-80412347) * f ^ 29)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 2
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_3 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 3 = ((((-40150401976) * f ^ 33) + (13398119109 * f ^ 32)) + (((-3753199577) * f ^ 31) + ((959656041 * f ^ 30) + ((-253335921) * f ^ 29)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 3
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_4 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 4 = ((((-16207597113) * f ^ 33) + (7336422826 * f ^ 32)) + (((-2969060510) * f ^ 31) + ((1029820401 * f ^ 30) + ((-271079009) * f ^ 29)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 4
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_5 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 5 = ((((-4144374514) * f ^ 33) + (2410099453 * f ^ 32)) + (((-1178840457) * f ^ 31) + ((471383595 * f ^ 30) + ((-156505144) * f ^ 29)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 5
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_6 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 6 = (((638301152 * f ^ 32) + ((-432126265) * f ^ 31)) + ((254012719 * f ^ 30) + (((-128022903) * f ^ 29) + (52256748 * f ^ 28)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 6
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_7 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 7 = (((54167208 * f ^ 32) + ((-56489136) * f ^ 31)) + ((50834063 * f ^ 30) + (((-38973225) * f ^ 29) + (25174006 * f ^ 28)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 7
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_8 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 8
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_9 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 9
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_10 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 10
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_11 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 11
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_12 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 12
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_13 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 13
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_14 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 14
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_15 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 15
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c5_16 (f : ℚ) :
 (p_tlTTwoQ2c5 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c5 f 16
 unfold c_tlTTwoQ2c5 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_0 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 0 = ((291212 * f ^ 28) + ((-21839) * f ^ 27)) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 0
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_1 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 1 = ((6713946 * f ^ 28) + ((-238713) * f ^ 27)) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 1
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_2 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 2 = ((31367496 * f ^ 28) + ((136391 * f ^ 27) + ((-21839) * f ^ 26))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 2
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_3 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 3 = (((42840422 * f ^ 28) + (4392342 * f ^ 27)) + ((378568 * f ^ 26) + ((-21839) * f ^ 25))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 3
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_4 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 4 = (((37974450 * f ^ 28) + ((-3757539) * f ^ 27)) + ((4096146 * f ^ 26) + ((-107679) * f ^ 25))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 4
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_5 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 5 = (((48510077 * f ^ 28) + ((-18098187) * f ^ 27)) + ((4529926 * f ^ 26) + ((869821 * f ^ 25) + ((-21839) * f ^ 24)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 5
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_6 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 6 = ((((-15785684) * f ^ 27) + (2014595 * f ^ 26)) + ((228260 * f ^ 25) + ((444085 * f ^ 24) + ((-21839) * f ^ 23)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 6
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_7 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 7 = ((((-13826978) * f ^ 27) + (6265354 * f ^ 26)) + (((-2406876) * f ^ 25) + ((711824 * f ^ 24) + (1516 * f ^ 23)))) := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 7
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_8 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 8 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 8
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_9 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 9 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 9
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_10 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 10 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 10
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_11 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 11 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 11
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_12 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 12 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 12
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_13 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 13 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 13
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_14 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 14 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 14
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_15 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 15 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 15
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

lemma fixed_tlTTwoQ2c6_16 (f : ℚ) :
 (p_tlTTwoQ2c6 f).coeff 16 = 0 := by
 have h := bridge_coeff_table_p_tlTTwoQ2c6 f 16
 unfold c_tlTTwoQ2c6 at h
 norm_num only [ite_true, ite_false, add_zero, zero_add] at h
 exact h

end MazurTransfer.Order27TTwo2Polynomial
open Polynomial MazurTransfer.Order27TTwo2Polynomial

lemma coefficient_12 (f : ℚ) : (leftSide f).coeff 12 = (rightSide f).coeff 12 := by
 norm_num only [leftSide, rightSide, Polynomial.coeff_mul, Polynomial.coeff_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_zero, ite_true, ite_false, add_zero, zero_add]
 try simp only [fixed_tlNSqP0c6_0, fixed_tlNSqP0c6_1, fixed_tlNSqP0c6_2, fixed_tlNSqP0c6_3, fixed_tlNSqP0c6_4, fixed_tlNSqP0c6_5, fixed_tlNSqP0c6_6, fixed_tlNSqP0c6_7, fixed_tlNSqP0c6_8, fixed_tlNSqP0c6_9, fixed_tlNSqP0c6_10, fixed_tlNSqP0c6_11, fixed_tlNSqP0c6_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlNSqP0c7_0, fixed_tlNSqP0c7_1, fixed_tlNSqP0c7_2, fixed_tlNSqP0c7_3, fixed_tlNSqP0c7_4, fixed_tlNSqP0c7_5, fixed_tlNSqP0c7_6, fixed_tlNSqP0c7_7, fixed_tlNSqP0c7_8, fixed_tlNSqP0c7_9, fixed_tlNSqP0c7_10, fixed_tlNSqP0c7_11, fixed_tlNSqP0c7_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlNSqP0c8_0, fixed_tlNSqP0c8_1, fixed_tlNSqP0c8_2, fixed_tlNSqP0c8_3, fixed_tlNSqP0c8_4, fixed_tlNSqP0c8_5, fixed_tlNSqP0c8_6, fixed_tlNSqP0c8_7, fixed_tlNSqP0c8_8, fixed_tlNSqP0c8_9, fixed_tlNSqP0c8_10, fixed_tlNSqP0c8_11, fixed_tlNSqP0c8_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlNSqP1c0_0, fixed_tlNSqP1c0_1, fixed_tlNSqP1c0_2, fixed_tlNSqP1c0_3, fixed_tlNSqP1c0_4, fixed_tlNSqP1c0_5, fixed_tlNSqP1c0_6, fixed_tlNSqP1c0_7, fixed_tlNSqP1c0_8, fixed_tlNSqP1c0_9, fixed_tlNSqP1c0_10, fixed_tlNSqP1c0_11, fixed_tlNSqP1c0_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlD0_0, fixed_tlD0_1, fixed_tlD0_2, fixed_tlD0_3, fixed_tlD0_4, fixed_tlD0_5, fixed_tlD0_6, fixed_tlD0_7, fixed_tlD0_8, fixed_tlD0_9, fixed_tlD0_10, fixed_tlD0_11, fixed_tlD0_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlD1_0, fixed_tlD1_1, fixed_tlD1_2, fixed_tlD1_3, fixed_tlD1_4, fixed_tlD1_5, fixed_tlD1_6, fixed_tlD1_7, fixed_tlD1_8, fixed_tlD1_9, fixed_tlD1_10, fixed_tlD1_11, fixed_tlD1_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT0_0, fixed_tlT0_1, fixed_tlT0_2, fixed_tlT0_3, fixed_tlT0_4, fixed_tlT0_5, fixed_tlT0_6, fixed_tlT0_7, fixed_tlT0_8, fixed_tlT0_9, fixed_tlT0_10, fixed_tlT0_11, fixed_tlT0_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT1_0, fixed_tlT1_1, fixed_tlT1_2, fixed_tlT1_3, fixed_tlT1_4, fixed_tlT1_5, fixed_tlT1_6, fixed_tlT1_7, fixed_tlT1_8, fixed_tlT1_9, fixed_tlT1_10, fixed_tlT1_11, fixed_tlT1_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT2_0, fixed_tlT2_1, fixed_tlT2_2, fixed_tlT2_3, fixed_tlT2_4, fixed_tlT2_5, fixed_tlT2_6, fixed_tlT2_7, fixed_tlT2_8, fixed_tlT2_9, fixed_tlT2_10, fixed_tlT2_11, fixed_tlT2_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT3_0, fixed_tlT3_1, fixed_tlT3_2, fixed_tlT3_3, fixed_tlT3_4, fixed_tlT3_5, fixed_tlT3_6, fixed_tlT3_7, fixed_tlT3_8, fixed_tlT3_9, fixed_tlT3_10, fixed_tlT3_11, fixed_tlT3_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c0_0, fixed_tlTTwoP2c0_1, fixed_tlTTwoP2c0_2, fixed_tlTTwoP2c0_3, fixed_tlTTwoP2c0_4, fixed_tlTTwoP2c0_5, fixed_tlTTwoP2c0_6, fixed_tlTTwoP2c0_7, fixed_tlTTwoP2c0_8, fixed_tlTTwoP2c0_9, fixed_tlTTwoP2c0_10, fixed_tlTTwoP2c0_11, fixed_tlTTwoP2c0_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c1_0, fixed_tlTTwoP2c1_1, fixed_tlTTwoP2c1_2, fixed_tlTTwoP2c1_3, fixed_tlTTwoP2c1_4, fixed_tlTTwoP2c1_5, fixed_tlTTwoP2c1_6, fixed_tlTTwoP2c1_7, fixed_tlTTwoP2c1_8, fixed_tlTTwoP2c1_9, fixed_tlTTwoP2c1_10, fixed_tlTTwoP2c1_11, fixed_tlTTwoP2c1_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c2_0, fixed_tlTTwoP2c2_1, fixed_tlTTwoP2c2_2, fixed_tlTTwoP2c2_3, fixed_tlTTwoP2c2_4, fixed_tlTTwoP2c2_5, fixed_tlTTwoP2c2_6, fixed_tlTTwoP2c2_7, fixed_tlTTwoP2c2_8, fixed_tlTTwoP2c2_9, fixed_tlTTwoP2c2_10, fixed_tlTTwoP2c2_11, fixed_tlTTwoP2c2_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c3_0, fixed_tlTTwoP2c3_1, fixed_tlTTwoP2c3_2, fixed_tlTTwoP2c3_3, fixed_tlTTwoP2c3_4, fixed_tlTTwoP2c3_5, fixed_tlTTwoP2c3_6, fixed_tlTTwoP2c3_7, fixed_tlTTwoP2c3_8, fixed_tlTTwoP2c3_9, fixed_tlTTwoP2c3_10, fixed_tlTTwoP2c3_11, fixed_tlTTwoP2c3_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c4_0, fixed_tlTTwoP2c4_1, fixed_tlTTwoP2c4_2, fixed_tlTTwoP2c4_3, fixed_tlTTwoP2c4_4, fixed_tlTTwoP2c4_5, fixed_tlTTwoP2c4_6, fixed_tlTTwoP2c4_7, fixed_tlTTwoP2c4_8, fixed_tlTTwoP2c4_9, fixed_tlTTwoP2c4_10, fixed_tlTTwoP2c4_11, fixed_tlTTwoP2c4_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c5_0, fixed_tlTTwoP2c5_1, fixed_tlTTwoP2c5_2, fixed_tlTTwoP2c5_3, fixed_tlTTwoP2c5_4, fixed_tlTTwoP2c5_5, fixed_tlTTwoP2c5_6, fixed_tlTTwoP2c5_7, fixed_tlTTwoP2c5_8, fixed_tlTTwoP2c5_9, fixed_tlTTwoP2c5_10, fixed_tlTTwoP2c5_11, fixed_tlTTwoP2c5_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c6_0, fixed_tlTTwoP2c6_1, fixed_tlTTwoP2c6_2, fixed_tlTTwoP2c6_3, fixed_tlTTwoP2c6_4, fixed_tlTTwoP2c6_5, fixed_tlTTwoP2c6_6, fixed_tlTTwoP2c6_7, fixed_tlTTwoP2c6_8, fixed_tlTTwoP2c6_9, fixed_tlTTwoP2c6_10, fixed_tlTTwoP2c6_11, fixed_tlTTwoP2c6_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c7_0, fixed_tlTTwoP2c7_1, fixed_tlTTwoP2c7_2, fixed_tlTTwoP2c7_3, fixed_tlTTwoP2c7_4, fixed_tlTTwoP2c7_5, fixed_tlTTwoP2c7_6, fixed_tlTTwoP2c7_7, fixed_tlTTwoP2c7_8, fixed_tlTTwoP2c7_9, fixed_tlTTwoP2c7_10, fixed_tlTTwoP2c7_11, fixed_tlTTwoP2c7_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c8_0, fixed_tlTTwoP2c8_1, fixed_tlTTwoP2c8_2, fixed_tlTTwoP2c8_3, fixed_tlTTwoP2c8_4, fixed_tlTTwoP2c8_5, fixed_tlTTwoP2c8_6, fixed_tlTTwoP2c8_7, fixed_tlTTwoP2c8_8, fixed_tlTTwoP2c8_9, fixed_tlTTwoP2c8_10, fixed_tlTTwoP2c8_11, fixed_tlTTwoP2c8_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c9_0, fixed_tlTTwoP2c9_1, fixed_tlTTwoP2c9_2, fixed_tlTTwoP2c9_3, fixed_tlTTwoP2c9_4, fixed_tlTTwoP2c9_5, fixed_tlTTwoP2c9_6, fixed_tlTTwoP2c9_7, fixed_tlTTwoP2c9_8, fixed_tlTTwoP2c9_9, fixed_tlTTwoP2c9_10, fixed_tlTTwoP2c9_11, fixed_tlTTwoP2c9_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c10_0, fixed_tlTTwoP2c10_1, fixed_tlTTwoP2c10_2, fixed_tlTTwoP2c10_3, fixed_tlTTwoP2c10_4, fixed_tlTTwoP2c10_5, fixed_tlTTwoP2c10_6, fixed_tlTTwoP2c10_7, fixed_tlTTwoP2c10_8, fixed_tlTTwoP2c10_9, fixed_tlTTwoP2c10_10, fixed_tlTTwoP2c10_11, fixed_tlTTwoP2c10_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c11_0, fixed_tlTTwoP2c11_1, fixed_tlTTwoP2c11_2, fixed_tlTTwoP2c11_3, fixed_tlTTwoP2c11_4, fixed_tlTTwoP2c11_5, fixed_tlTTwoP2c11_6, fixed_tlTTwoP2c11_7, fixed_tlTTwoP2c11_8, fixed_tlTTwoP2c11_9, fixed_tlTTwoP2c11_10, fixed_tlTTwoP2c11_11, fixed_tlTTwoP2c11_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c12_0, fixed_tlTTwoP2c12_1, fixed_tlTTwoP2c12_2, fixed_tlTTwoP2c12_3, fixed_tlTTwoP2c12_4, fixed_tlTTwoP2c12_5, fixed_tlTTwoP2c12_6, fixed_tlTTwoP2c12_7, fixed_tlTTwoP2c12_8, fixed_tlTTwoP2c12_9, fixed_tlTTwoP2c12_10, fixed_tlTTwoP2c12_11, fixed_tlTTwoP2c12_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c13_0, fixed_tlTTwoP2c13_1, fixed_tlTTwoP2c13_2, fixed_tlTTwoP2c13_3, fixed_tlTTwoP2c13_4, fixed_tlTTwoP2c13_5, fixed_tlTTwoP2c13_6, fixed_tlTTwoP2c13_7, fixed_tlTTwoP2c13_8, fixed_tlTTwoP2c13_9, fixed_tlTTwoP2c13_10, fixed_tlTTwoP2c13_11, fixed_tlTTwoP2c13_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c14_0, fixed_tlTTwoP2c14_1, fixed_tlTTwoP2c14_2, fixed_tlTTwoP2c14_3, fixed_tlTTwoP2c14_4, fixed_tlTTwoP2c14_5, fixed_tlTTwoP2c14_6, fixed_tlTTwoP2c14_7, fixed_tlTTwoP2c14_8, fixed_tlTTwoP2c14_9, fixed_tlTTwoP2c14_10, fixed_tlTTwoP2c14_11, fixed_tlTTwoP2c14_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c15_0, fixed_tlTTwoP2c15_1, fixed_tlTTwoP2c15_2, fixed_tlTTwoP2c15_3, fixed_tlTTwoP2c15_4, fixed_tlTTwoP2c15_5, fixed_tlTTwoP2c15_6, fixed_tlTTwoP2c15_7, fixed_tlTTwoP2c15_8, fixed_tlTTwoP2c15_9, fixed_tlTTwoP2c15_10, fixed_tlTTwoP2c15_11, fixed_tlTTwoP2c15_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c0_0, fixed_tlTTwoQ2c0_1, fixed_tlTTwoQ2c0_2, fixed_tlTTwoQ2c0_3, fixed_tlTTwoQ2c0_4, fixed_tlTTwoQ2c0_5, fixed_tlTTwoQ2c0_6, fixed_tlTTwoQ2c0_7, fixed_tlTTwoQ2c0_8, fixed_tlTTwoQ2c0_9, fixed_tlTTwoQ2c0_10, fixed_tlTTwoQ2c0_11, fixed_tlTTwoQ2c0_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c1_0, fixed_tlTTwoQ2c1_1, fixed_tlTTwoQ2c1_2, fixed_tlTTwoQ2c1_3, fixed_tlTTwoQ2c1_4, fixed_tlTTwoQ2c1_5, fixed_tlTTwoQ2c1_6, fixed_tlTTwoQ2c1_7, fixed_tlTTwoQ2c1_8, fixed_tlTTwoQ2c1_9, fixed_tlTTwoQ2c1_10, fixed_tlTTwoQ2c1_11, fixed_tlTTwoQ2c1_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c2_0, fixed_tlTTwoQ2c2_1, fixed_tlTTwoQ2c2_2, fixed_tlTTwoQ2c2_3, fixed_tlTTwoQ2c2_4, fixed_tlTTwoQ2c2_5, fixed_tlTTwoQ2c2_6, fixed_tlTTwoQ2c2_7, fixed_tlTTwoQ2c2_8, fixed_tlTTwoQ2c2_9, fixed_tlTTwoQ2c2_10, fixed_tlTTwoQ2c2_11, fixed_tlTTwoQ2c2_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c3_0, fixed_tlTTwoQ2c3_1, fixed_tlTTwoQ2c3_2, fixed_tlTTwoQ2c3_3, fixed_tlTTwoQ2c3_4, fixed_tlTTwoQ2c3_5, fixed_tlTTwoQ2c3_6, fixed_tlTTwoQ2c3_7, fixed_tlTTwoQ2c3_8, fixed_tlTTwoQ2c3_9, fixed_tlTTwoQ2c3_10, fixed_tlTTwoQ2c3_11, fixed_tlTTwoQ2c3_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c4_0, fixed_tlTTwoQ2c4_1, fixed_tlTTwoQ2c4_2, fixed_tlTTwoQ2c4_3, fixed_tlTTwoQ2c4_4, fixed_tlTTwoQ2c4_5, fixed_tlTTwoQ2c4_6, fixed_tlTTwoQ2c4_7, fixed_tlTTwoQ2c4_8, fixed_tlTTwoQ2c4_9, fixed_tlTTwoQ2c4_10, fixed_tlTTwoQ2c4_11, fixed_tlTTwoQ2c4_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c5_0, fixed_tlTTwoQ2c5_1, fixed_tlTTwoQ2c5_2, fixed_tlTTwoQ2c5_3, fixed_tlTTwoQ2c5_4, fixed_tlTTwoQ2c5_5, fixed_tlTTwoQ2c5_6, fixed_tlTTwoQ2c5_7, fixed_tlTTwoQ2c5_8, fixed_tlTTwoQ2c5_9, fixed_tlTTwoQ2c5_10, fixed_tlTTwoQ2c5_11, fixed_tlTTwoQ2c5_12, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c6_0, fixed_tlTTwoQ2c6_1, fixed_tlTTwoQ2c6_2, fixed_tlTTwoQ2c6_3, fixed_tlTTwoQ2c6_4, fixed_tlTTwoQ2c6_5, fixed_tlTTwoQ2c6_6, fixed_tlTTwoQ2c6_7, fixed_tlTTwoQ2c6_8, fixed_tlTTwoQ2c6_9, fixed_tlTTwoQ2c6_10, fixed_tlTTwoQ2c6_11, fixed_tlTTwoQ2c6_12, add_zero, zero_add, mul_zero, zero_mul]
 try ring

lemma coefficient_13 (f : ℚ) : (leftSide f).coeff 13 = (rightSide f).coeff 13 := by
 norm_num only [leftSide, rightSide, Polynomial.coeff_mul, Polynomial.coeff_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_zero, ite_true, ite_false, add_zero, zero_add]
 try simp only [fixed_tlNSqP0c6_0, fixed_tlNSqP0c6_1, fixed_tlNSqP0c6_2, fixed_tlNSqP0c6_3, fixed_tlNSqP0c6_4, fixed_tlNSqP0c6_5, fixed_tlNSqP0c6_6, fixed_tlNSqP0c6_7, fixed_tlNSqP0c6_8, fixed_tlNSqP0c6_9, fixed_tlNSqP0c6_10, fixed_tlNSqP0c6_11, fixed_tlNSqP0c6_12, fixed_tlNSqP0c6_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlNSqP0c7_0, fixed_tlNSqP0c7_1, fixed_tlNSqP0c7_2, fixed_tlNSqP0c7_3, fixed_tlNSqP0c7_4, fixed_tlNSqP0c7_5, fixed_tlNSqP0c7_6, fixed_tlNSqP0c7_7, fixed_tlNSqP0c7_8, fixed_tlNSqP0c7_9, fixed_tlNSqP0c7_10, fixed_tlNSqP0c7_11, fixed_tlNSqP0c7_12, fixed_tlNSqP0c7_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlNSqP0c8_0, fixed_tlNSqP0c8_1, fixed_tlNSqP0c8_2, fixed_tlNSqP0c8_3, fixed_tlNSqP0c8_4, fixed_tlNSqP0c8_5, fixed_tlNSqP0c8_6, fixed_tlNSqP0c8_7, fixed_tlNSqP0c8_8, fixed_tlNSqP0c8_9, fixed_tlNSqP0c8_10, fixed_tlNSqP0c8_11, fixed_tlNSqP0c8_12, fixed_tlNSqP0c8_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlNSqP1c0_0, fixed_tlNSqP1c0_1, fixed_tlNSqP1c0_2, fixed_tlNSqP1c0_3, fixed_tlNSqP1c0_4, fixed_tlNSqP1c0_5, fixed_tlNSqP1c0_6, fixed_tlNSqP1c0_7, fixed_tlNSqP1c0_8, fixed_tlNSqP1c0_9, fixed_tlNSqP1c0_10, fixed_tlNSqP1c0_11, fixed_tlNSqP1c0_12, fixed_tlNSqP1c0_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlD0_0, fixed_tlD0_1, fixed_tlD0_2, fixed_tlD0_3, fixed_tlD0_4, fixed_tlD0_5, fixed_tlD0_6, fixed_tlD0_7, fixed_tlD0_8, fixed_tlD0_9, fixed_tlD0_10, fixed_tlD0_11, fixed_tlD0_12, fixed_tlD0_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlD1_0, fixed_tlD1_1, fixed_tlD1_2, fixed_tlD1_3, fixed_tlD1_4, fixed_tlD1_5, fixed_tlD1_6, fixed_tlD1_7, fixed_tlD1_8, fixed_tlD1_9, fixed_tlD1_10, fixed_tlD1_11, fixed_tlD1_12, fixed_tlD1_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT0_0, fixed_tlT0_1, fixed_tlT0_2, fixed_tlT0_3, fixed_tlT0_4, fixed_tlT0_5, fixed_tlT0_6, fixed_tlT0_7, fixed_tlT0_8, fixed_tlT0_9, fixed_tlT0_10, fixed_tlT0_11, fixed_tlT0_12, fixed_tlT0_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT1_0, fixed_tlT1_1, fixed_tlT1_2, fixed_tlT1_3, fixed_tlT1_4, fixed_tlT1_5, fixed_tlT1_6, fixed_tlT1_7, fixed_tlT1_8, fixed_tlT1_9, fixed_tlT1_10, fixed_tlT1_11, fixed_tlT1_12, fixed_tlT1_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT2_0, fixed_tlT2_1, fixed_tlT2_2, fixed_tlT2_3, fixed_tlT2_4, fixed_tlT2_5, fixed_tlT2_6, fixed_tlT2_7, fixed_tlT2_8, fixed_tlT2_9, fixed_tlT2_10, fixed_tlT2_11, fixed_tlT2_12, fixed_tlT2_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT3_0, fixed_tlT3_1, fixed_tlT3_2, fixed_tlT3_3, fixed_tlT3_4, fixed_tlT3_5, fixed_tlT3_6, fixed_tlT3_7, fixed_tlT3_8, fixed_tlT3_9, fixed_tlT3_10, fixed_tlT3_11, fixed_tlT3_12, fixed_tlT3_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c0_0, fixed_tlTTwoP2c0_1, fixed_tlTTwoP2c0_2, fixed_tlTTwoP2c0_3, fixed_tlTTwoP2c0_4, fixed_tlTTwoP2c0_5, fixed_tlTTwoP2c0_6, fixed_tlTTwoP2c0_7, fixed_tlTTwoP2c0_8, fixed_tlTTwoP2c0_9, fixed_tlTTwoP2c0_10, fixed_tlTTwoP2c0_11, fixed_tlTTwoP2c0_12, fixed_tlTTwoP2c0_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c1_0, fixed_tlTTwoP2c1_1, fixed_tlTTwoP2c1_2, fixed_tlTTwoP2c1_3, fixed_tlTTwoP2c1_4, fixed_tlTTwoP2c1_5, fixed_tlTTwoP2c1_6, fixed_tlTTwoP2c1_7, fixed_tlTTwoP2c1_8, fixed_tlTTwoP2c1_9, fixed_tlTTwoP2c1_10, fixed_tlTTwoP2c1_11, fixed_tlTTwoP2c1_12, fixed_tlTTwoP2c1_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c2_0, fixed_tlTTwoP2c2_1, fixed_tlTTwoP2c2_2, fixed_tlTTwoP2c2_3, fixed_tlTTwoP2c2_4, fixed_tlTTwoP2c2_5, fixed_tlTTwoP2c2_6, fixed_tlTTwoP2c2_7, fixed_tlTTwoP2c2_8, fixed_tlTTwoP2c2_9, fixed_tlTTwoP2c2_10, fixed_tlTTwoP2c2_11, fixed_tlTTwoP2c2_12, fixed_tlTTwoP2c2_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c3_0, fixed_tlTTwoP2c3_1, fixed_tlTTwoP2c3_2, fixed_tlTTwoP2c3_3, fixed_tlTTwoP2c3_4, fixed_tlTTwoP2c3_5, fixed_tlTTwoP2c3_6, fixed_tlTTwoP2c3_7, fixed_tlTTwoP2c3_8, fixed_tlTTwoP2c3_9, fixed_tlTTwoP2c3_10, fixed_tlTTwoP2c3_11, fixed_tlTTwoP2c3_12, fixed_tlTTwoP2c3_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c4_0, fixed_tlTTwoP2c4_1, fixed_tlTTwoP2c4_2, fixed_tlTTwoP2c4_3, fixed_tlTTwoP2c4_4, fixed_tlTTwoP2c4_5, fixed_tlTTwoP2c4_6, fixed_tlTTwoP2c4_7, fixed_tlTTwoP2c4_8, fixed_tlTTwoP2c4_9, fixed_tlTTwoP2c4_10, fixed_tlTTwoP2c4_11, fixed_tlTTwoP2c4_12, fixed_tlTTwoP2c4_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c5_0, fixed_tlTTwoP2c5_1, fixed_tlTTwoP2c5_2, fixed_tlTTwoP2c5_3, fixed_tlTTwoP2c5_4, fixed_tlTTwoP2c5_5, fixed_tlTTwoP2c5_6, fixed_tlTTwoP2c5_7, fixed_tlTTwoP2c5_8, fixed_tlTTwoP2c5_9, fixed_tlTTwoP2c5_10, fixed_tlTTwoP2c5_11, fixed_tlTTwoP2c5_12, fixed_tlTTwoP2c5_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c6_0, fixed_tlTTwoP2c6_1, fixed_tlTTwoP2c6_2, fixed_tlTTwoP2c6_3, fixed_tlTTwoP2c6_4, fixed_tlTTwoP2c6_5, fixed_tlTTwoP2c6_6, fixed_tlTTwoP2c6_7, fixed_tlTTwoP2c6_8, fixed_tlTTwoP2c6_9, fixed_tlTTwoP2c6_10, fixed_tlTTwoP2c6_11, fixed_tlTTwoP2c6_12, fixed_tlTTwoP2c6_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c7_0, fixed_tlTTwoP2c7_1, fixed_tlTTwoP2c7_2, fixed_tlTTwoP2c7_3, fixed_tlTTwoP2c7_4, fixed_tlTTwoP2c7_5, fixed_tlTTwoP2c7_6, fixed_tlTTwoP2c7_7, fixed_tlTTwoP2c7_8, fixed_tlTTwoP2c7_9, fixed_tlTTwoP2c7_10, fixed_tlTTwoP2c7_11, fixed_tlTTwoP2c7_12, fixed_tlTTwoP2c7_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c8_0, fixed_tlTTwoP2c8_1, fixed_tlTTwoP2c8_2, fixed_tlTTwoP2c8_3, fixed_tlTTwoP2c8_4, fixed_tlTTwoP2c8_5, fixed_tlTTwoP2c8_6, fixed_tlTTwoP2c8_7, fixed_tlTTwoP2c8_8, fixed_tlTTwoP2c8_9, fixed_tlTTwoP2c8_10, fixed_tlTTwoP2c8_11, fixed_tlTTwoP2c8_12, fixed_tlTTwoP2c8_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c9_0, fixed_tlTTwoP2c9_1, fixed_tlTTwoP2c9_2, fixed_tlTTwoP2c9_3, fixed_tlTTwoP2c9_4, fixed_tlTTwoP2c9_5, fixed_tlTTwoP2c9_6, fixed_tlTTwoP2c9_7, fixed_tlTTwoP2c9_8, fixed_tlTTwoP2c9_9, fixed_tlTTwoP2c9_10, fixed_tlTTwoP2c9_11, fixed_tlTTwoP2c9_12, fixed_tlTTwoP2c9_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c10_0, fixed_tlTTwoP2c10_1, fixed_tlTTwoP2c10_2, fixed_tlTTwoP2c10_3, fixed_tlTTwoP2c10_4, fixed_tlTTwoP2c10_5, fixed_tlTTwoP2c10_6, fixed_tlTTwoP2c10_7, fixed_tlTTwoP2c10_8, fixed_tlTTwoP2c10_9, fixed_tlTTwoP2c10_10, fixed_tlTTwoP2c10_11, fixed_tlTTwoP2c10_12, fixed_tlTTwoP2c10_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c11_0, fixed_tlTTwoP2c11_1, fixed_tlTTwoP2c11_2, fixed_tlTTwoP2c11_3, fixed_tlTTwoP2c11_4, fixed_tlTTwoP2c11_5, fixed_tlTTwoP2c11_6, fixed_tlTTwoP2c11_7, fixed_tlTTwoP2c11_8, fixed_tlTTwoP2c11_9, fixed_tlTTwoP2c11_10, fixed_tlTTwoP2c11_11, fixed_tlTTwoP2c11_12, fixed_tlTTwoP2c11_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c12_0, fixed_tlTTwoP2c12_1, fixed_tlTTwoP2c12_2, fixed_tlTTwoP2c12_3, fixed_tlTTwoP2c12_4, fixed_tlTTwoP2c12_5, fixed_tlTTwoP2c12_6, fixed_tlTTwoP2c12_7, fixed_tlTTwoP2c12_8, fixed_tlTTwoP2c12_9, fixed_tlTTwoP2c12_10, fixed_tlTTwoP2c12_11, fixed_tlTTwoP2c12_12, fixed_tlTTwoP2c12_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c13_0, fixed_tlTTwoP2c13_1, fixed_tlTTwoP2c13_2, fixed_tlTTwoP2c13_3, fixed_tlTTwoP2c13_4, fixed_tlTTwoP2c13_5, fixed_tlTTwoP2c13_6, fixed_tlTTwoP2c13_7, fixed_tlTTwoP2c13_8, fixed_tlTTwoP2c13_9, fixed_tlTTwoP2c13_10, fixed_tlTTwoP2c13_11, fixed_tlTTwoP2c13_12, fixed_tlTTwoP2c13_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c14_0, fixed_tlTTwoP2c14_1, fixed_tlTTwoP2c14_2, fixed_tlTTwoP2c14_3, fixed_tlTTwoP2c14_4, fixed_tlTTwoP2c14_5, fixed_tlTTwoP2c14_6, fixed_tlTTwoP2c14_7, fixed_tlTTwoP2c14_8, fixed_tlTTwoP2c14_9, fixed_tlTTwoP2c14_10, fixed_tlTTwoP2c14_11, fixed_tlTTwoP2c14_12, fixed_tlTTwoP2c14_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c15_0, fixed_tlTTwoP2c15_1, fixed_tlTTwoP2c15_2, fixed_tlTTwoP2c15_3, fixed_tlTTwoP2c15_4, fixed_tlTTwoP2c15_5, fixed_tlTTwoP2c15_6, fixed_tlTTwoP2c15_7, fixed_tlTTwoP2c15_8, fixed_tlTTwoP2c15_9, fixed_tlTTwoP2c15_10, fixed_tlTTwoP2c15_11, fixed_tlTTwoP2c15_12, fixed_tlTTwoP2c15_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c0_0, fixed_tlTTwoQ2c0_1, fixed_tlTTwoQ2c0_2, fixed_tlTTwoQ2c0_3, fixed_tlTTwoQ2c0_4, fixed_tlTTwoQ2c0_5, fixed_tlTTwoQ2c0_6, fixed_tlTTwoQ2c0_7, fixed_tlTTwoQ2c0_8, fixed_tlTTwoQ2c0_9, fixed_tlTTwoQ2c0_10, fixed_tlTTwoQ2c0_11, fixed_tlTTwoQ2c0_12, fixed_tlTTwoQ2c0_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c1_0, fixed_tlTTwoQ2c1_1, fixed_tlTTwoQ2c1_2, fixed_tlTTwoQ2c1_3, fixed_tlTTwoQ2c1_4, fixed_tlTTwoQ2c1_5, fixed_tlTTwoQ2c1_6, fixed_tlTTwoQ2c1_7, fixed_tlTTwoQ2c1_8, fixed_tlTTwoQ2c1_9, fixed_tlTTwoQ2c1_10, fixed_tlTTwoQ2c1_11, fixed_tlTTwoQ2c1_12, fixed_tlTTwoQ2c1_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c2_0, fixed_tlTTwoQ2c2_1, fixed_tlTTwoQ2c2_2, fixed_tlTTwoQ2c2_3, fixed_tlTTwoQ2c2_4, fixed_tlTTwoQ2c2_5, fixed_tlTTwoQ2c2_6, fixed_tlTTwoQ2c2_7, fixed_tlTTwoQ2c2_8, fixed_tlTTwoQ2c2_9, fixed_tlTTwoQ2c2_10, fixed_tlTTwoQ2c2_11, fixed_tlTTwoQ2c2_12, fixed_tlTTwoQ2c2_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c3_0, fixed_tlTTwoQ2c3_1, fixed_tlTTwoQ2c3_2, fixed_tlTTwoQ2c3_3, fixed_tlTTwoQ2c3_4, fixed_tlTTwoQ2c3_5, fixed_tlTTwoQ2c3_6, fixed_tlTTwoQ2c3_7, fixed_tlTTwoQ2c3_8, fixed_tlTTwoQ2c3_9, fixed_tlTTwoQ2c3_10, fixed_tlTTwoQ2c3_11, fixed_tlTTwoQ2c3_12, fixed_tlTTwoQ2c3_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c4_0, fixed_tlTTwoQ2c4_1, fixed_tlTTwoQ2c4_2, fixed_tlTTwoQ2c4_3, fixed_tlTTwoQ2c4_4, fixed_tlTTwoQ2c4_5, fixed_tlTTwoQ2c4_6, fixed_tlTTwoQ2c4_7, fixed_tlTTwoQ2c4_8, fixed_tlTTwoQ2c4_9, fixed_tlTTwoQ2c4_10, fixed_tlTTwoQ2c4_11, fixed_tlTTwoQ2c4_12, fixed_tlTTwoQ2c4_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c5_0, fixed_tlTTwoQ2c5_1, fixed_tlTTwoQ2c5_2, fixed_tlTTwoQ2c5_3, fixed_tlTTwoQ2c5_4, fixed_tlTTwoQ2c5_5, fixed_tlTTwoQ2c5_6, fixed_tlTTwoQ2c5_7, fixed_tlTTwoQ2c5_8, fixed_tlTTwoQ2c5_9, fixed_tlTTwoQ2c5_10, fixed_tlTTwoQ2c5_11, fixed_tlTTwoQ2c5_12, fixed_tlTTwoQ2c5_13, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c6_0, fixed_tlTTwoQ2c6_1, fixed_tlTTwoQ2c6_2, fixed_tlTTwoQ2c6_3, fixed_tlTTwoQ2c6_4, fixed_tlTTwoQ2c6_5, fixed_tlTTwoQ2c6_6, fixed_tlTTwoQ2c6_7, fixed_tlTTwoQ2c6_8, fixed_tlTTwoQ2c6_9, fixed_tlTTwoQ2c6_10, fixed_tlTTwoQ2c6_11, fixed_tlTTwoQ2c6_12, fixed_tlTTwoQ2c6_13, add_zero, zero_add, mul_zero, zero_mul]
 try ring

lemma coefficient_14 (f : ℚ) : (leftSide f).coeff 14 = (rightSide f).coeff 14 := by
 norm_num only [leftSide, rightSide, Polynomial.coeff_mul, Polynomial.coeff_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_zero, ite_true, ite_false, add_zero, zero_add]
 try simp only [fixed_tlNSqP0c6_0, fixed_tlNSqP0c6_1, fixed_tlNSqP0c6_2, fixed_tlNSqP0c6_3, fixed_tlNSqP0c6_4, fixed_tlNSqP0c6_5, fixed_tlNSqP0c6_6, fixed_tlNSqP0c6_7, fixed_tlNSqP0c6_8, fixed_tlNSqP0c6_9, fixed_tlNSqP0c6_10, fixed_tlNSqP0c6_11, fixed_tlNSqP0c6_12, fixed_tlNSqP0c6_13, fixed_tlNSqP0c6_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlNSqP0c7_0, fixed_tlNSqP0c7_1, fixed_tlNSqP0c7_2, fixed_tlNSqP0c7_3, fixed_tlNSqP0c7_4, fixed_tlNSqP0c7_5, fixed_tlNSqP0c7_6, fixed_tlNSqP0c7_7, fixed_tlNSqP0c7_8, fixed_tlNSqP0c7_9, fixed_tlNSqP0c7_10, fixed_tlNSqP0c7_11, fixed_tlNSqP0c7_12, fixed_tlNSqP0c7_13, fixed_tlNSqP0c7_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlNSqP0c8_0, fixed_tlNSqP0c8_1, fixed_tlNSqP0c8_2, fixed_tlNSqP0c8_3, fixed_tlNSqP0c8_4, fixed_tlNSqP0c8_5, fixed_tlNSqP0c8_6, fixed_tlNSqP0c8_7, fixed_tlNSqP0c8_8, fixed_tlNSqP0c8_9, fixed_tlNSqP0c8_10, fixed_tlNSqP0c8_11, fixed_tlNSqP0c8_12, fixed_tlNSqP0c8_13, fixed_tlNSqP0c8_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlNSqP1c0_0, fixed_tlNSqP1c0_1, fixed_tlNSqP1c0_2, fixed_tlNSqP1c0_3, fixed_tlNSqP1c0_4, fixed_tlNSqP1c0_5, fixed_tlNSqP1c0_6, fixed_tlNSqP1c0_7, fixed_tlNSqP1c0_8, fixed_tlNSqP1c0_9, fixed_tlNSqP1c0_10, fixed_tlNSqP1c0_11, fixed_tlNSqP1c0_12, fixed_tlNSqP1c0_13, fixed_tlNSqP1c0_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlD0_0, fixed_tlD0_1, fixed_tlD0_2, fixed_tlD0_3, fixed_tlD0_4, fixed_tlD0_5, fixed_tlD0_6, fixed_tlD0_7, fixed_tlD0_8, fixed_tlD0_9, fixed_tlD0_10, fixed_tlD0_11, fixed_tlD0_12, fixed_tlD0_13, fixed_tlD0_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlD1_0, fixed_tlD1_1, fixed_tlD1_2, fixed_tlD1_3, fixed_tlD1_4, fixed_tlD1_5, fixed_tlD1_6, fixed_tlD1_7, fixed_tlD1_8, fixed_tlD1_9, fixed_tlD1_10, fixed_tlD1_11, fixed_tlD1_12, fixed_tlD1_13, fixed_tlD1_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT0_0, fixed_tlT0_1, fixed_tlT0_2, fixed_tlT0_3, fixed_tlT0_4, fixed_tlT0_5, fixed_tlT0_6, fixed_tlT0_7, fixed_tlT0_8, fixed_tlT0_9, fixed_tlT0_10, fixed_tlT0_11, fixed_tlT0_12, fixed_tlT0_13, fixed_tlT0_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT1_0, fixed_tlT1_1, fixed_tlT1_2, fixed_tlT1_3, fixed_tlT1_4, fixed_tlT1_5, fixed_tlT1_6, fixed_tlT1_7, fixed_tlT1_8, fixed_tlT1_9, fixed_tlT1_10, fixed_tlT1_11, fixed_tlT1_12, fixed_tlT1_13, fixed_tlT1_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT2_0, fixed_tlT2_1, fixed_tlT2_2, fixed_tlT2_3, fixed_tlT2_4, fixed_tlT2_5, fixed_tlT2_6, fixed_tlT2_7, fixed_tlT2_8, fixed_tlT2_9, fixed_tlT2_10, fixed_tlT2_11, fixed_tlT2_12, fixed_tlT2_13, fixed_tlT2_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT3_0, fixed_tlT3_1, fixed_tlT3_2, fixed_tlT3_3, fixed_tlT3_4, fixed_tlT3_5, fixed_tlT3_6, fixed_tlT3_7, fixed_tlT3_8, fixed_tlT3_9, fixed_tlT3_10, fixed_tlT3_11, fixed_tlT3_12, fixed_tlT3_13, fixed_tlT3_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c0_0, fixed_tlTTwoP2c0_1, fixed_tlTTwoP2c0_2, fixed_tlTTwoP2c0_3, fixed_tlTTwoP2c0_4, fixed_tlTTwoP2c0_5, fixed_tlTTwoP2c0_6, fixed_tlTTwoP2c0_7, fixed_tlTTwoP2c0_8, fixed_tlTTwoP2c0_9, fixed_tlTTwoP2c0_10, fixed_tlTTwoP2c0_11, fixed_tlTTwoP2c0_12, fixed_tlTTwoP2c0_13, fixed_tlTTwoP2c0_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c1_0, fixed_tlTTwoP2c1_1, fixed_tlTTwoP2c1_2, fixed_tlTTwoP2c1_3, fixed_tlTTwoP2c1_4, fixed_tlTTwoP2c1_5, fixed_tlTTwoP2c1_6, fixed_tlTTwoP2c1_7, fixed_tlTTwoP2c1_8, fixed_tlTTwoP2c1_9, fixed_tlTTwoP2c1_10, fixed_tlTTwoP2c1_11, fixed_tlTTwoP2c1_12, fixed_tlTTwoP2c1_13, fixed_tlTTwoP2c1_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c2_0, fixed_tlTTwoP2c2_1, fixed_tlTTwoP2c2_2, fixed_tlTTwoP2c2_3, fixed_tlTTwoP2c2_4, fixed_tlTTwoP2c2_5, fixed_tlTTwoP2c2_6, fixed_tlTTwoP2c2_7, fixed_tlTTwoP2c2_8, fixed_tlTTwoP2c2_9, fixed_tlTTwoP2c2_10, fixed_tlTTwoP2c2_11, fixed_tlTTwoP2c2_12, fixed_tlTTwoP2c2_13, fixed_tlTTwoP2c2_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c3_0, fixed_tlTTwoP2c3_1, fixed_tlTTwoP2c3_2, fixed_tlTTwoP2c3_3, fixed_tlTTwoP2c3_4, fixed_tlTTwoP2c3_5, fixed_tlTTwoP2c3_6, fixed_tlTTwoP2c3_7, fixed_tlTTwoP2c3_8, fixed_tlTTwoP2c3_9, fixed_tlTTwoP2c3_10, fixed_tlTTwoP2c3_11, fixed_tlTTwoP2c3_12, fixed_tlTTwoP2c3_13, fixed_tlTTwoP2c3_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c4_0, fixed_tlTTwoP2c4_1, fixed_tlTTwoP2c4_2, fixed_tlTTwoP2c4_3, fixed_tlTTwoP2c4_4, fixed_tlTTwoP2c4_5, fixed_tlTTwoP2c4_6, fixed_tlTTwoP2c4_7, fixed_tlTTwoP2c4_8, fixed_tlTTwoP2c4_9, fixed_tlTTwoP2c4_10, fixed_tlTTwoP2c4_11, fixed_tlTTwoP2c4_12, fixed_tlTTwoP2c4_13, fixed_tlTTwoP2c4_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c5_0, fixed_tlTTwoP2c5_1, fixed_tlTTwoP2c5_2, fixed_tlTTwoP2c5_3, fixed_tlTTwoP2c5_4, fixed_tlTTwoP2c5_5, fixed_tlTTwoP2c5_6, fixed_tlTTwoP2c5_7, fixed_tlTTwoP2c5_8, fixed_tlTTwoP2c5_9, fixed_tlTTwoP2c5_10, fixed_tlTTwoP2c5_11, fixed_tlTTwoP2c5_12, fixed_tlTTwoP2c5_13, fixed_tlTTwoP2c5_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c6_0, fixed_tlTTwoP2c6_1, fixed_tlTTwoP2c6_2, fixed_tlTTwoP2c6_3, fixed_tlTTwoP2c6_4, fixed_tlTTwoP2c6_5, fixed_tlTTwoP2c6_6, fixed_tlTTwoP2c6_7, fixed_tlTTwoP2c6_8, fixed_tlTTwoP2c6_9, fixed_tlTTwoP2c6_10, fixed_tlTTwoP2c6_11, fixed_tlTTwoP2c6_12, fixed_tlTTwoP2c6_13, fixed_tlTTwoP2c6_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c7_0, fixed_tlTTwoP2c7_1, fixed_tlTTwoP2c7_2, fixed_tlTTwoP2c7_3, fixed_tlTTwoP2c7_4, fixed_tlTTwoP2c7_5, fixed_tlTTwoP2c7_6, fixed_tlTTwoP2c7_7, fixed_tlTTwoP2c7_8, fixed_tlTTwoP2c7_9, fixed_tlTTwoP2c7_10, fixed_tlTTwoP2c7_11, fixed_tlTTwoP2c7_12, fixed_tlTTwoP2c7_13, fixed_tlTTwoP2c7_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c8_0, fixed_tlTTwoP2c8_1, fixed_tlTTwoP2c8_2, fixed_tlTTwoP2c8_3, fixed_tlTTwoP2c8_4, fixed_tlTTwoP2c8_5, fixed_tlTTwoP2c8_6, fixed_tlTTwoP2c8_7, fixed_tlTTwoP2c8_8, fixed_tlTTwoP2c8_9, fixed_tlTTwoP2c8_10, fixed_tlTTwoP2c8_11, fixed_tlTTwoP2c8_12, fixed_tlTTwoP2c8_13, fixed_tlTTwoP2c8_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c9_0, fixed_tlTTwoP2c9_1, fixed_tlTTwoP2c9_2, fixed_tlTTwoP2c9_3, fixed_tlTTwoP2c9_4, fixed_tlTTwoP2c9_5, fixed_tlTTwoP2c9_6, fixed_tlTTwoP2c9_7, fixed_tlTTwoP2c9_8, fixed_tlTTwoP2c9_9, fixed_tlTTwoP2c9_10, fixed_tlTTwoP2c9_11, fixed_tlTTwoP2c9_12, fixed_tlTTwoP2c9_13, fixed_tlTTwoP2c9_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c10_0, fixed_tlTTwoP2c10_1, fixed_tlTTwoP2c10_2, fixed_tlTTwoP2c10_3, fixed_tlTTwoP2c10_4, fixed_tlTTwoP2c10_5, fixed_tlTTwoP2c10_6, fixed_tlTTwoP2c10_7, fixed_tlTTwoP2c10_8, fixed_tlTTwoP2c10_9, fixed_tlTTwoP2c10_10, fixed_tlTTwoP2c10_11, fixed_tlTTwoP2c10_12, fixed_tlTTwoP2c10_13, fixed_tlTTwoP2c10_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c11_0, fixed_tlTTwoP2c11_1, fixed_tlTTwoP2c11_2, fixed_tlTTwoP2c11_3, fixed_tlTTwoP2c11_4, fixed_tlTTwoP2c11_5, fixed_tlTTwoP2c11_6, fixed_tlTTwoP2c11_7, fixed_tlTTwoP2c11_8, fixed_tlTTwoP2c11_9, fixed_tlTTwoP2c11_10, fixed_tlTTwoP2c11_11, fixed_tlTTwoP2c11_12, fixed_tlTTwoP2c11_13, fixed_tlTTwoP2c11_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c12_0, fixed_tlTTwoP2c12_1, fixed_tlTTwoP2c12_2, fixed_tlTTwoP2c12_3, fixed_tlTTwoP2c12_4, fixed_tlTTwoP2c12_5, fixed_tlTTwoP2c12_6, fixed_tlTTwoP2c12_7, fixed_tlTTwoP2c12_8, fixed_tlTTwoP2c12_9, fixed_tlTTwoP2c12_10, fixed_tlTTwoP2c12_11, fixed_tlTTwoP2c12_12, fixed_tlTTwoP2c12_13, fixed_tlTTwoP2c12_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c13_0, fixed_tlTTwoP2c13_1, fixed_tlTTwoP2c13_2, fixed_tlTTwoP2c13_3, fixed_tlTTwoP2c13_4, fixed_tlTTwoP2c13_5, fixed_tlTTwoP2c13_6, fixed_tlTTwoP2c13_7, fixed_tlTTwoP2c13_8, fixed_tlTTwoP2c13_9, fixed_tlTTwoP2c13_10, fixed_tlTTwoP2c13_11, fixed_tlTTwoP2c13_12, fixed_tlTTwoP2c13_13, fixed_tlTTwoP2c13_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c14_0, fixed_tlTTwoP2c14_1, fixed_tlTTwoP2c14_2, fixed_tlTTwoP2c14_3, fixed_tlTTwoP2c14_4, fixed_tlTTwoP2c14_5, fixed_tlTTwoP2c14_6, fixed_tlTTwoP2c14_7, fixed_tlTTwoP2c14_8, fixed_tlTTwoP2c14_9, fixed_tlTTwoP2c14_10, fixed_tlTTwoP2c14_11, fixed_tlTTwoP2c14_12, fixed_tlTTwoP2c14_13, fixed_tlTTwoP2c14_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c15_0, fixed_tlTTwoP2c15_1, fixed_tlTTwoP2c15_2, fixed_tlTTwoP2c15_3, fixed_tlTTwoP2c15_4, fixed_tlTTwoP2c15_5, fixed_tlTTwoP2c15_6, fixed_tlTTwoP2c15_7, fixed_tlTTwoP2c15_8, fixed_tlTTwoP2c15_9, fixed_tlTTwoP2c15_10, fixed_tlTTwoP2c15_11, fixed_tlTTwoP2c15_12, fixed_tlTTwoP2c15_13, fixed_tlTTwoP2c15_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c0_0, fixed_tlTTwoQ2c0_1, fixed_tlTTwoQ2c0_2, fixed_tlTTwoQ2c0_3, fixed_tlTTwoQ2c0_4, fixed_tlTTwoQ2c0_5, fixed_tlTTwoQ2c0_6, fixed_tlTTwoQ2c0_7, fixed_tlTTwoQ2c0_8, fixed_tlTTwoQ2c0_9, fixed_tlTTwoQ2c0_10, fixed_tlTTwoQ2c0_11, fixed_tlTTwoQ2c0_12, fixed_tlTTwoQ2c0_13, fixed_tlTTwoQ2c0_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c1_0, fixed_tlTTwoQ2c1_1, fixed_tlTTwoQ2c1_2, fixed_tlTTwoQ2c1_3, fixed_tlTTwoQ2c1_4, fixed_tlTTwoQ2c1_5, fixed_tlTTwoQ2c1_6, fixed_tlTTwoQ2c1_7, fixed_tlTTwoQ2c1_8, fixed_tlTTwoQ2c1_9, fixed_tlTTwoQ2c1_10, fixed_tlTTwoQ2c1_11, fixed_tlTTwoQ2c1_12, fixed_tlTTwoQ2c1_13, fixed_tlTTwoQ2c1_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c2_0, fixed_tlTTwoQ2c2_1, fixed_tlTTwoQ2c2_2, fixed_tlTTwoQ2c2_3, fixed_tlTTwoQ2c2_4, fixed_tlTTwoQ2c2_5, fixed_tlTTwoQ2c2_6, fixed_tlTTwoQ2c2_7, fixed_tlTTwoQ2c2_8, fixed_tlTTwoQ2c2_9, fixed_tlTTwoQ2c2_10, fixed_tlTTwoQ2c2_11, fixed_tlTTwoQ2c2_12, fixed_tlTTwoQ2c2_13, fixed_tlTTwoQ2c2_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c3_0, fixed_tlTTwoQ2c3_1, fixed_tlTTwoQ2c3_2, fixed_tlTTwoQ2c3_3, fixed_tlTTwoQ2c3_4, fixed_tlTTwoQ2c3_5, fixed_tlTTwoQ2c3_6, fixed_tlTTwoQ2c3_7, fixed_tlTTwoQ2c3_8, fixed_tlTTwoQ2c3_9, fixed_tlTTwoQ2c3_10, fixed_tlTTwoQ2c3_11, fixed_tlTTwoQ2c3_12, fixed_tlTTwoQ2c3_13, fixed_tlTTwoQ2c3_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c4_0, fixed_tlTTwoQ2c4_1, fixed_tlTTwoQ2c4_2, fixed_tlTTwoQ2c4_3, fixed_tlTTwoQ2c4_4, fixed_tlTTwoQ2c4_5, fixed_tlTTwoQ2c4_6, fixed_tlTTwoQ2c4_7, fixed_tlTTwoQ2c4_8, fixed_tlTTwoQ2c4_9, fixed_tlTTwoQ2c4_10, fixed_tlTTwoQ2c4_11, fixed_tlTTwoQ2c4_12, fixed_tlTTwoQ2c4_13, fixed_tlTTwoQ2c4_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c5_0, fixed_tlTTwoQ2c5_1, fixed_tlTTwoQ2c5_2, fixed_tlTTwoQ2c5_3, fixed_tlTTwoQ2c5_4, fixed_tlTTwoQ2c5_5, fixed_tlTTwoQ2c5_6, fixed_tlTTwoQ2c5_7, fixed_tlTTwoQ2c5_8, fixed_tlTTwoQ2c5_9, fixed_tlTTwoQ2c5_10, fixed_tlTTwoQ2c5_11, fixed_tlTTwoQ2c5_12, fixed_tlTTwoQ2c5_13, fixed_tlTTwoQ2c5_14, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c6_0, fixed_tlTTwoQ2c6_1, fixed_tlTTwoQ2c6_2, fixed_tlTTwoQ2c6_3, fixed_tlTTwoQ2c6_4, fixed_tlTTwoQ2c6_5, fixed_tlTTwoQ2c6_6, fixed_tlTTwoQ2c6_7, fixed_tlTTwoQ2c6_8, fixed_tlTTwoQ2c6_9, fixed_tlTTwoQ2c6_10, fixed_tlTTwoQ2c6_11, fixed_tlTTwoQ2c6_12, fixed_tlTTwoQ2c6_13, fixed_tlTTwoQ2c6_14, add_zero, zero_add, mul_zero, zero_mul]
 try ring

lemma coefficient_15 (f : ℚ) : (leftSide f).coeff 15 = (rightSide f).coeff 15 := by
 norm_num only [leftSide, rightSide, Polynomial.coeff_mul, Polynomial.coeff_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_zero, ite_true, ite_false, add_zero, zero_add]
 try simp only [fixed_tlNSqP0c6_0, fixed_tlNSqP0c6_1, fixed_tlNSqP0c6_2, fixed_tlNSqP0c6_3, fixed_tlNSqP0c6_4, fixed_tlNSqP0c6_5, fixed_tlNSqP0c6_6, fixed_tlNSqP0c6_7, fixed_tlNSqP0c6_8, fixed_tlNSqP0c6_9, fixed_tlNSqP0c6_10, fixed_tlNSqP0c6_11, fixed_tlNSqP0c6_12, fixed_tlNSqP0c6_13, fixed_tlNSqP0c6_14, fixed_tlNSqP0c6_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlNSqP0c7_0, fixed_tlNSqP0c7_1, fixed_tlNSqP0c7_2, fixed_tlNSqP0c7_3, fixed_tlNSqP0c7_4, fixed_tlNSqP0c7_5, fixed_tlNSqP0c7_6, fixed_tlNSqP0c7_7, fixed_tlNSqP0c7_8, fixed_tlNSqP0c7_9, fixed_tlNSqP0c7_10, fixed_tlNSqP0c7_11, fixed_tlNSqP0c7_12, fixed_tlNSqP0c7_13, fixed_tlNSqP0c7_14, fixed_tlNSqP0c7_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlNSqP0c8_0, fixed_tlNSqP0c8_1, fixed_tlNSqP0c8_2, fixed_tlNSqP0c8_3, fixed_tlNSqP0c8_4, fixed_tlNSqP0c8_5, fixed_tlNSqP0c8_6, fixed_tlNSqP0c8_7, fixed_tlNSqP0c8_8, fixed_tlNSqP0c8_9, fixed_tlNSqP0c8_10, fixed_tlNSqP0c8_11, fixed_tlNSqP0c8_12, fixed_tlNSqP0c8_13, fixed_tlNSqP0c8_14, fixed_tlNSqP0c8_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlNSqP1c0_0, fixed_tlNSqP1c0_1, fixed_tlNSqP1c0_2, fixed_tlNSqP1c0_3, fixed_tlNSqP1c0_4, fixed_tlNSqP1c0_5, fixed_tlNSqP1c0_6, fixed_tlNSqP1c0_7, fixed_tlNSqP1c0_8, fixed_tlNSqP1c0_9, fixed_tlNSqP1c0_10, fixed_tlNSqP1c0_11, fixed_tlNSqP1c0_12, fixed_tlNSqP1c0_13, fixed_tlNSqP1c0_14, fixed_tlNSqP1c0_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlD0_0, fixed_tlD0_1, fixed_tlD0_2, fixed_tlD0_3, fixed_tlD0_4, fixed_tlD0_5, fixed_tlD0_6, fixed_tlD0_7, fixed_tlD0_8, fixed_tlD0_9, fixed_tlD0_10, fixed_tlD0_11, fixed_tlD0_12, fixed_tlD0_13, fixed_tlD0_14, fixed_tlD0_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlD1_0, fixed_tlD1_1, fixed_tlD1_2, fixed_tlD1_3, fixed_tlD1_4, fixed_tlD1_5, fixed_tlD1_6, fixed_tlD1_7, fixed_tlD1_8, fixed_tlD1_9, fixed_tlD1_10, fixed_tlD1_11, fixed_tlD1_12, fixed_tlD1_13, fixed_tlD1_14, fixed_tlD1_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT0_0, fixed_tlT0_1, fixed_tlT0_2, fixed_tlT0_3, fixed_tlT0_4, fixed_tlT0_5, fixed_tlT0_6, fixed_tlT0_7, fixed_tlT0_8, fixed_tlT0_9, fixed_tlT0_10, fixed_tlT0_11, fixed_tlT0_12, fixed_tlT0_13, fixed_tlT0_14, fixed_tlT0_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT1_0, fixed_tlT1_1, fixed_tlT1_2, fixed_tlT1_3, fixed_tlT1_4, fixed_tlT1_5, fixed_tlT1_6, fixed_tlT1_7, fixed_tlT1_8, fixed_tlT1_9, fixed_tlT1_10, fixed_tlT1_11, fixed_tlT1_12, fixed_tlT1_13, fixed_tlT1_14, fixed_tlT1_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT2_0, fixed_tlT2_1, fixed_tlT2_2, fixed_tlT2_3, fixed_tlT2_4, fixed_tlT2_5, fixed_tlT2_6, fixed_tlT2_7, fixed_tlT2_8, fixed_tlT2_9, fixed_tlT2_10, fixed_tlT2_11, fixed_tlT2_12, fixed_tlT2_13, fixed_tlT2_14, fixed_tlT2_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlT3_0, fixed_tlT3_1, fixed_tlT3_2, fixed_tlT3_3, fixed_tlT3_4, fixed_tlT3_5, fixed_tlT3_6, fixed_tlT3_7, fixed_tlT3_8, fixed_tlT3_9, fixed_tlT3_10, fixed_tlT3_11, fixed_tlT3_12, fixed_tlT3_13, fixed_tlT3_14, fixed_tlT3_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c0_0, fixed_tlTTwoP2c0_1, fixed_tlTTwoP2c0_2, fixed_tlTTwoP2c0_3, fixed_tlTTwoP2c0_4, fixed_tlTTwoP2c0_5, fixed_tlTTwoP2c0_6, fixed_tlTTwoP2c0_7, fixed_tlTTwoP2c0_8, fixed_tlTTwoP2c0_9, fixed_tlTTwoP2c0_10, fixed_tlTTwoP2c0_11, fixed_tlTTwoP2c0_12, fixed_tlTTwoP2c0_13, fixed_tlTTwoP2c0_14, fixed_tlTTwoP2c0_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c1_0, fixed_tlTTwoP2c1_1, fixed_tlTTwoP2c1_2, fixed_tlTTwoP2c1_3, fixed_tlTTwoP2c1_4, fixed_tlTTwoP2c1_5, fixed_tlTTwoP2c1_6, fixed_tlTTwoP2c1_7, fixed_tlTTwoP2c1_8, fixed_tlTTwoP2c1_9, fixed_tlTTwoP2c1_10, fixed_tlTTwoP2c1_11, fixed_tlTTwoP2c1_12, fixed_tlTTwoP2c1_13, fixed_tlTTwoP2c1_14, fixed_tlTTwoP2c1_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c2_0, fixed_tlTTwoP2c2_1, fixed_tlTTwoP2c2_2, fixed_tlTTwoP2c2_3, fixed_tlTTwoP2c2_4, fixed_tlTTwoP2c2_5, fixed_tlTTwoP2c2_6, fixed_tlTTwoP2c2_7, fixed_tlTTwoP2c2_8, fixed_tlTTwoP2c2_9, fixed_tlTTwoP2c2_10, fixed_tlTTwoP2c2_11, fixed_tlTTwoP2c2_12, fixed_tlTTwoP2c2_13, fixed_tlTTwoP2c2_14, fixed_tlTTwoP2c2_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c3_0, fixed_tlTTwoP2c3_1, fixed_tlTTwoP2c3_2, fixed_tlTTwoP2c3_3, fixed_tlTTwoP2c3_4, fixed_tlTTwoP2c3_5, fixed_tlTTwoP2c3_6, fixed_tlTTwoP2c3_7, fixed_tlTTwoP2c3_8, fixed_tlTTwoP2c3_9, fixed_tlTTwoP2c3_10, fixed_tlTTwoP2c3_11, fixed_tlTTwoP2c3_12, fixed_tlTTwoP2c3_13, fixed_tlTTwoP2c3_14, fixed_tlTTwoP2c3_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c4_0, fixed_tlTTwoP2c4_1, fixed_tlTTwoP2c4_2, fixed_tlTTwoP2c4_3, fixed_tlTTwoP2c4_4, fixed_tlTTwoP2c4_5, fixed_tlTTwoP2c4_6, fixed_tlTTwoP2c4_7, fixed_tlTTwoP2c4_8, fixed_tlTTwoP2c4_9, fixed_tlTTwoP2c4_10, fixed_tlTTwoP2c4_11, fixed_tlTTwoP2c4_12, fixed_tlTTwoP2c4_13, fixed_tlTTwoP2c4_14, fixed_tlTTwoP2c4_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c5_0, fixed_tlTTwoP2c5_1, fixed_tlTTwoP2c5_2, fixed_tlTTwoP2c5_3, fixed_tlTTwoP2c5_4, fixed_tlTTwoP2c5_5, fixed_tlTTwoP2c5_6, fixed_tlTTwoP2c5_7, fixed_tlTTwoP2c5_8, fixed_tlTTwoP2c5_9, fixed_tlTTwoP2c5_10, fixed_tlTTwoP2c5_11, fixed_tlTTwoP2c5_12, fixed_tlTTwoP2c5_13, fixed_tlTTwoP2c5_14, fixed_tlTTwoP2c5_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c6_0, fixed_tlTTwoP2c6_1, fixed_tlTTwoP2c6_2, fixed_tlTTwoP2c6_3, fixed_tlTTwoP2c6_4, fixed_tlTTwoP2c6_5, fixed_tlTTwoP2c6_6, fixed_tlTTwoP2c6_7, fixed_tlTTwoP2c6_8, fixed_tlTTwoP2c6_9, fixed_tlTTwoP2c6_10, fixed_tlTTwoP2c6_11, fixed_tlTTwoP2c6_12, fixed_tlTTwoP2c6_13, fixed_tlTTwoP2c6_14, fixed_tlTTwoP2c6_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c7_0, fixed_tlTTwoP2c7_1, fixed_tlTTwoP2c7_2, fixed_tlTTwoP2c7_3, fixed_tlTTwoP2c7_4, fixed_tlTTwoP2c7_5, fixed_tlTTwoP2c7_6, fixed_tlTTwoP2c7_7, fixed_tlTTwoP2c7_8, fixed_tlTTwoP2c7_9, fixed_tlTTwoP2c7_10, fixed_tlTTwoP2c7_11, fixed_tlTTwoP2c7_12, fixed_tlTTwoP2c7_13, fixed_tlTTwoP2c7_14, fixed_tlTTwoP2c7_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c8_0, fixed_tlTTwoP2c8_1, fixed_tlTTwoP2c8_2, fixed_tlTTwoP2c8_3, fixed_tlTTwoP2c8_4, fixed_tlTTwoP2c8_5, fixed_tlTTwoP2c8_6, fixed_tlTTwoP2c8_7, fixed_tlTTwoP2c8_8, fixed_tlTTwoP2c8_9, fixed_tlTTwoP2c8_10, fixed_tlTTwoP2c8_11, fixed_tlTTwoP2c8_12, fixed_tlTTwoP2c8_13, fixed_tlTTwoP2c8_14, fixed_tlTTwoP2c8_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c9_0, fixed_tlTTwoP2c9_1, fixed_tlTTwoP2c9_2, fixed_tlTTwoP2c9_3, fixed_tlTTwoP2c9_4, fixed_tlTTwoP2c9_5, fixed_tlTTwoP2c9_6, fixed_tlTTwoP2c9_7, fixed_tlTTwoP2c9_8, fixed_tlTTwoP2c9_9, fixed_tlTTwoP2c9_10, fixed_tlTTwoP2c9_11, fixed_tlTTwoP2c9_12, fixed_tlTTwoP2c9_13, fixed_tlTTwoP2c9_14, fixed_tlTTwoP2c9_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c10_0, fixed_tlTTwoP2c10_1, fixed_tlTTwoP2c10_2, fixed_tlTTwoP2c10_3, fixed_tlTTwoP2c10_4, fixed_tlTTwoP2c10_5, fixed_tlTTwoP2c10_6, fixed_tlTTwoP2c10_7, fixed_tlTTwoP2c10_8, fixed_tlTTwoP2c10_9, fixed_tlTTwoP2c10_10, fixed_tlTTwoP2c10_11, fixed_tlTTwoP2c10_12, fixed_tlTTwoP2c10_13, fixed_tlTTwoP2c10_14, fixed_tlTTwoP2c10_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c11_0, fixed_tlTTwoP2c11_1, fixed_tlTTwoP2c11_2, fixed_tlTTwoP2c11_3, fixed_tlTTwoP2c11_4, fixed_tlTTwoP2c11_5, fixed_tlTTwoP2c11_6, fixed_tlTTwoP2c11_7, fixed_tlTTwoP2c11_8, fixed_tlTTwoP2c11_9, fixed_tlTTwoP2c11_10, fixed_tlTTwoP2c11_11, fixed_tlTTwoP2c11_12, fixed_tlTTwoP2c11_13, fixed_tlTTwoP2c11_14, fixed_tlTTwoP2c11_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c12_0, fixed_tlTTwoP2c12_1, fixed_tlTTwoP2c12_2, fixed_tlTTwoP2c12_3, fixed_tlTTwoP2c12_4, fixed_tlTTwoP2c12_5, fixed_tlTTwoP2c12_6, fixed_tlTTwoP2c12_7, fixed_tlTTwoP2c12_8, fixed_tlTTwoP2c12_9, fixed_tlTTwoP2c12_10, fixed_tlTTwoP2c12_11, fixed_tlTTwoP2c12_12, fixed_tlTTwoP2c12_13, fixed_tlTTwoP2c12_14, fixed_tlTTwoP2c12_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c13_0, fixed_tlTTwoP2c13_1, fixed_tlTTwoP2c13_2, fixed_tlTTwoP2c13_3, fixed_tlTTwoP2c13_4, fixed_tlTTwoP2c13_5, fixed_tlTTwoP2c13_6, fixed_tlTTwoP2c13_7, fixed_tlTTwoP2c13_8, fixed_tlTTwoP2c13_9, fixed_tlTTwoP2c13_10, fixed_tlTTwoP2c13_11, fixed_tlTTwoP2c13_12, fixed_tlTTwoP2c13_13, fixed_tlTTwoP2c13_14, fixed_tlTTwoP2c13_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c14_0, fixed_tlTTwoP2c14_1, fixed_tlTTwoP2c14_2, fixed_tlTTwoP2c14_3, fixed_tlTTwoP2c14_4, fixed_tlTTwoP2c14_5, fixed_tlTTwoP2c14_6, fixed_tlTTwoP2c14_7, fixed_tlTTwoP2c14_8, fixed_tlTTwoP2c14_9, fixed_tlTTwoP2c14_10, fixed_tlTTwoP2c14_11, fixed_tlTTwoP2c14_12, fixed_tlTTwoP2c14_13, fixed_tlTTwoP2c14_14, fixed_tlTTwoP2c14_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoP2c15_0, fixed_tlTTwoP2c15_1, fixed_tlTTwoP2c15_2, fixed_tlTTwoP2c15_3, fixed_tlTTwoP2c15_4, fixed_tlTTwoP2c15_5, fixed_tlTTwoP2c15_6, fixed_tlTTwoP2c15_7, fixed_tlTTwoP2c15_8, fixed_tlTTwoP2c15_9, fixed_tlTTwoP2c15_10, fixed_tlTTwoP2c15_11, fixed_tlTTwoP2c15_12, fixed_tlTTwoP2c15_13, fixed_tlTTwoP2c15_14, fixed_tlTTwoP2c15_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c0_0, fixed_tlTTwoQ2c0_1, fixed_tlTTwoQ2c0_2, fixed_tlTTwoQ2c0_3, fixed_tlTTwoQ2c0_4, fixed_tlTTwoQ2c0_5, fixed_tlTTwoQ2c0_6, fixed_tlTTwoQ2c0_7, fixed_tlTTwoQ2c0_8, fixed_tlTTwoQ2c0_9, fixed_tlTTwoQ2c0_10, fixed_tlTTwoQ2c0_11, fixed_tlTTwoQ2c0_12, fixed_tlTTwoQ2c0_13, fixed_tlTTwoQ2c0_14, fixed_tlTTwoQ2c0_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c1_0, fixed_tlTTwoQ2c1_1, fixed_tlTTwoQ2c1_2, fixed_tlTTwoQ2c1_3, fixed_tlTTwoQ2c1_4, fixed_tlTTwoQ2c1_5, fixed_tlTTwoQ2c1_6, fixed_tlTTwoQ2c1_7, fixed_tlTTwoQ2c1_8, fixed_tlTTwoQ2c1_9, fixed_tlTTwoQ2c1_10, fixed_tlTTwoQ2c1_11, fixed_tlTTwoQ2c1_12, fixed_tlTTwoQ2c1_13, fixed_tlTTwoQ2c1_14, fixed_tlTTwoQ2c1_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c2_0, fixed_tlTTwoQ2c2_1, fixed_tlTTwoQ2c2_2, fixed_tlTTwoQ2c2_3, fixed_tlTTwoQ2c2_4, fixed_tlTTwoQ2c2_5, fixed_tlTTwoQ2c2_6, fixed_tlTTwoQ2c2_7, fixed_tlTTwoQ2c2_8, fixed_tlTTwoQ2c2_9, fixed_tlTTwoQ2c2_10, fixed_tlTTwoQ2c2_11, fixed_tlTTwoQ2c2_12, fixed_tlTTwoQ2c2_13, fixed_tlTTwoQ2c2_14, fixed_tlTTwoQ2c2_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c3_0, fixed_tlTTwoQ2c3_1, fixed_tlTTwoQ2c3_2, fixed_tlTTwoQ2c3_3, fixed_tlTTwoQ2c3_4, fixed_tlTTwoQ2c3_5, fixed_tlTTwoQ2c3_6, fixed_tlTTwoQ2c3_7, fixed_tlTTwoQ2c3_8, fixed_tlTTwoQ2c3_9, fixed_tlTTwoQ2c3_10, fixed_tlTTwoQ2c3_11, fixed_tlTTwoQ2c3_12, fixed_tlTTwoQ2c3_13, fixed_tlTTwoQ2c3_14, fixed_tlTTwoQ2c3_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c4_0, fixed_tlTTwoQ2c4_1, fixed_tlTTwoQ2c4_2, fixed_tlTTwoQ2c4_3, fixed_tlTTwoQ2c4_4, fixed_tlTTwoQ2c4_5, fixed_tlTTwoQ2c4_6, fixed_tlTTwoQ2c4_7, fixed_tlTTwoQ2c4_8, fixed_tlTTwoQ2c4_9, fixed_tlTTwoQ2c4_10, fixed_tlTTwoQ2c4_11, fixed_tlTTwoQ2c4_12, fixed_tlTTwoQ2c4_13, fixed_tlTTwoQ2c4_14, fixed_tlTTwoQ2c4_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c5_0, fixed_tlTTwoQ2c5_1, fixed_tlTTwoQ2c5_2, fixed_tlTTwoQ2c5_3, fixed_tlTTwoQ2c5_4, fixed_tlTTwoQ2c5_5, fixed_tlTTwoQ2c5_6, fixed_tlTTwoQ2c5_7, fixed_tlTTwoQ2c5_8, fixed_tlTTwoQ2c5_9, fixed_tlTTwoQ2c5_10, fixed_tlTTwoQ2c5_11, fixed_tlTTwoQ2c5_12, fixed_tlTTwoQ2c5_13, fixed_tlTTwoQ2c5_14, fixed_tlTTwoQ2c5_15, add_zero, zero_add, mul_zero, zero_mul]
 try simp only [fixed_tlTTwoQ2c6_0, fixed_tlTTwoQ2c6_1, fixed_tlTTwoQ2c6_2, fixed_tlTTwoQ2c6_3, fixed_tlTTwoQ2c6_4, fixed_tlTTwoQ2c6_5, fixed_tlTTwoQ2c6_6, fixed_tlTTwoQ2c6_7, fixed_tlTTwoQ2c6_8, fixed_tlTTwoQ2c6_9, fixed_tlTTwoQ2c6_10, fixed_tlTTwoQ2c6_11, fixed_tlTTwoQ2c6_12, fixed_tlTTwoQ2c6_13, fixed_tlTTwoQ2c6_14, fixed_tlTTwoQ2c6_15, add_zero, zero_add, mul_zero, zero_mul]
 try ring

theorem solution :
∀ (f : ℚ),
((leftSide f).coeff 12 = (rightSide f).coeff 12) ∧
((leftSide f).coeff 13 = (rightSide f).coeff 13) ∧
((leftSide f).coeff 14 = (rightSide f).coeff 14) ∧
((leftSide f).coeff 15 = (rightSide f).coeff 15) := by
 intro f
 exact ⟨coefficient_12 f, coefficient_13 f, coefficient_14 f, coefficient_15 f⟩
#print axioms solution
