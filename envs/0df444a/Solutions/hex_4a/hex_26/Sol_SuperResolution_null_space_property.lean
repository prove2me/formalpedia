-- Prove2me | solution 1 for SuperResolution.null_space_property
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T10:50:19.296565+00:00
-- url     : https://prove2.me/submissions/aa0b5d5d-c845-4ec4-b551-91f21b9deecf

import Mathlib
import Definitions.hex_18.hex_69.Def_SuperResolution_Basic

section
section
section
namespace AetherTrigGrid
open Real

private theorem c0 : (1 / 1 : ℝ) ≤ Real.cos ((0 : ℝ) * Real.pi / 16) ∧ Real.cos ((0 : ℝ) * Real.pi / 16) ≤ (1 / 1 : ℝ) := by
  norm_num [show ((0 : ℝ) * Real.pi / 16) = 0 by ring]

private theorem c8 : (0 / 1 : ℝ) ≤ Real.cos ((8 : ℝ) * Real.pi / 16) ∧ Real.cos ((8 : ℝ) * Real.pi / 16) ≤ (0 / 1 : ℝ) := by
  norm_num [show ((8 : ℝ) * Real.pi / 16) = Real.pi / 2 by ring]

private theorem c4 : (35355339 / 50000000 : ℝ) ≤ Real.cos ((4 : ℝ) * Real.pi / 16) ∧ Real.cos ((4 : ℝ) * Real.pi / 16) ≤ (707106783 / 1000000000 : ℝ) := by
  have h := c8
  have eq : Real.cos (2 * ((4 : ℝ) * Real.pi / 16)) = Real.cos ((8 : ℝ) * Real.pi / 16) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((4 : ℝ) * Real.pi / 16) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (707106783 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c2 : (923879531 / 1000000000 : ℝ) ≤ Real.cos ((2 : ℝ) * Real.pi / 16) ∧ Real.cos ((2 : ℝ) * Real.pi / 16) ≤ (184775907 / 200000000 : ℝ) := by
  have h := c4
  have eq : Real.cos (2 * ((2 : ℝ) * Real.pi / 16)) = Real.cos ((4 : ℝ) * Real.pi / 16) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((2 : ℝ) * Real.pi / 16) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (184775907 / 200000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c1 : (980785279 / 1000000000 : ℝ) ≤ Real.cos ((1 : ℝ) * Real.pi / 16) ∧ Real.cos ((1 : ℝ) * Real.pi / 16) ≤ (980785283 / 1000000000 : ℝ) := by
  have h := c2
  have eq : Real.cos (2 * ((1 : ℝ) * Real.pi / 16)) = Real.cos ((2 : ℝ) * Real.pi / 16) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((1 : ℝ) * Real.pi / 16) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (980785283 / 1000000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c6 : (38268343 / 100000000 : ℝ) ≤ Real.cos ((6 : ℝ) * Real.pi / 16) ∧ Real.cos ((6 : ℝ) * Real.pi / 16) ≤ (76536687 / 200000000 : ℝ) := by
  have h := c4
  have eq : Real.cos (2 * ((6 : ℝ) * Real.pi / 16)) = -Real.cos ((4 : ℝ) * Real.pi / 16) := by
    rw [show 2 * ((6 : ℝ) * Real.pi / 16) = Real.pi - ((4 : ℝ) * Real.pi / 16) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((6 : ℝ) * Real.pi / 16) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (76536687 / 200000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c3 : (83146961 / 100000000 : ℝ) ≤ Real.cos ((3 : ℝ) * Real.pi / 16) ∧ Real.cos ((3 : ℝ) * Real.pi / 16) ≤ (166293923 / 200000000 : ℝ) := by
  have h := c6
  have eq : Real.cos (2 * ((3 : ℝ) * Real.pi / 16)) = Real.cos ((6 : ℝ) * Real.pi / 16) := by congr 1 <;> ring
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((3 : ℝ) * Real.pi / 16) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (166293923 / 200000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c5 : (55557023 / 100000000 : ℝ) ≤ Real.cos ((5 : ℝ) * Real.pi / 16) ∧ Real.cos ((5 : ℝ) * Real.pi / 16) ≤ (138892559 / 250000000 : ℝ) := by
  have h := c6
  have eq : Real.cos (2 * ((5 : ℝ) * Real.pi / 16)) = -Real.cos ((6 : ℝ) * Real.pi / 16) := by
    rw [show 2 * ((5 : ℝ) * Real.pi / 16) = Real.pi - ((6 : ℝ) * Real.pi / 16) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((5 : ℝ) * Real.pi / 16) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (138892559 / 250000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem c7 : (195090317 / 1000000000 : ℝ) ≤ Real.cos ((7 : ℝ) * Real.pi / 16) ∧ Real.cos ((7 : ℝ) * Real.pi / 16) ≤ (7803613 / 40000000 : ℝ) := by
  have h := c2
  have eq : Real.cos (2 * ((7 : ℝ) * Real.pi / 16)) = -Real.cos ((2 : ℝ) * Real.pi / 16) := by
    rw [show 2 * ((7 : ℝ) * Real.pi / 16) = Real.pi - ((2 : ℝ) * Real.pi / 16) by ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul] at eq
  have pos : 0 ≤ Real.cos ((7 : ℝ) * Real.pi / 16) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  constructor
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self pos hcontra
    nlinarith only [eq, h.1, h.2, hlt]
  · by_contra! hcontra
    have hlt := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (7803613 / 40000000 : ℝ)) hcontra
    nlinarith only [eq, h.1, h.2, hlt]

private theorem s0 : Real.sin ((0 : ℝ) * Real.pi / 16) ≤ 0/1000 := by
  have eq : Real.sin ((0 : ℝ) * Real.pi / 16) = Real.cos ((8 : ℝ) * Real.pi / 16) := by
    exact (Real.cos_pi_div_two_sub _).symm.trans (congrArg Real.cos (show Real.pi/2 - ((0 : ℝ) * Real.pi / 16) = ((8 : ℝ) * Real.pi / 16) by ring))
  rw [eq]
  linarith only [c8 |>.2]

private theorem s1 : Real.sin ((1 : ℝ) * Real.pi / 16) ≤ 196/1000 := by
  have eq : Real.sin ((1 : ℝ) * Real.pi / 16) = Real.cos ((7 : ℝ) * Real.pi / 16) := by
    exact (Real.cos_pi_div_two_sub _).symm.trans (congrArg Real.cos (show Real.pi/2 - ((1 : ℝ) * Real.pi / 16) = ((7 : ℝ) * Real.pi / 16) by ring))
  rw [eq]
  linarith only [c7 |>.2]

private theorem s2 : Real.sin ((2 : ℝ) * Real.pi / 16) ≤ 383/1000 := by
  have eq : Real.sin ((2 : ℝ) * Real.pi / 16) = Real.cos ((6 : ℝ) * Real.pi / 16) := by
    exact (Real.cos_pi_div_two_sub _).symm.trans (congrArg Real.cos (show Real.pi/2 - ((2 : ℝ) * Real.pi / 16) = ((6 : ℝ) * Real.pi / 16) by ring))
  rw [eq]
  linarith only [c6 |>.2]

private theorem s3 : Real.sin ((3 : ℝ) * Real.pi / 16) ≤ 556/1000 := by
  have eq : Real.sin ((3 : ℝ) * Real.pi / 16) = Real.cos ((5 : ℝ) * Real.pi / 16) := by
    exact (Real.cos_pi_div_two_sub _).symm.trans (congrArg Real.cos (show Real.pi/2 - ((3 : ℝ) * Real.pi / 16) = ((5 : ℝ) * Real.pi / 16) by ring))
  rw [eq]
  linarith only [c5 |>.2]

private theorem s4 : Real.sin ((4 : ℝ) * Real.pi / 16) ≤ 708/1000 := by
  have eq : Real.sin ((4 : ℝ) * Real.pi / 16) = Real.cos ((4 : ℝ) * Real.pi / 16) := by
    exact (Real.cos_pi_div_two_sub _).symm.trans (congrArg Real.cos (show Real.pi/2 - ((4 : ℝ) * Real.pi / 16) = ((4 : ℝ) * Real.pi / 16) by ring))
  rw [eq]
  linarith only [c4 |>.2]

private theorem s5 : Real.sin ((5 : ℝ) * Real.pi / 16) ≤ 832/1000 := by
  have eq : Real.sin ((5 : ℝ) * Real.pi / 16) = Real.cos ((3 : ℝ) * Real.pi / 16) := by
    exact (Real.cos_pi_div_two_sub _).symm.trans (congrArg Real.cos (show Real.pi/2 - ((5 : ℝ) * Real.pi / 16) = ((3 : ℝ) * Real.pi / 16) by ring))
  rw [eq]
  linarith only [c3 |>.2]

private theorem s6 : Real.sin ((6 : ℝ) * Real.pi / 16) ≤ 924/1000 := by
  have eq : Real.sin ((6 : ℝ) * Real.pi / 16) = Real.cos ((2 : ℝ) * Real.pi / 16) := by
    exact (Real.cos_pi_div_two_sub _).symm.trans (congrArg Real.cos (show Real.pi/2 - ((6 : ℝ) * Real.pi / 16) = ((2 : ℝ) * Real.pi / 16) by ring))
  rw [eq]
  linarith only [c2 |>.2]

private theorem s7 : Real.sin ((7 : ℝ) * Real.pi / 16) ≤ 981/1000 := by
  have eq : Real.sin ((7 : ℝ) * Real.pi / 16) = Real.cos ((1 : ℝ) * Real.pi / 16) := by
    exact (Real.cos_pi_div_two_sub _).symm.trans (congrArg Real.cos (show Real.pi/2 - ((7 : ℝ) * Real.pi / 16) = ((1 : ℝ) * Real.pi / 16) by ring))
  rw [eq]
  linarith only [c1 |>.2]

private theorem s8 : Real.sin ((8 : ℝ) * Real.pi / 16) ≤ 1000/1000 := by
  have eq : Real.sin ((8 : ℝ) * Real.pi / 16) = Real.cos ((0 : ℝ) * Real.pi / 16) := by
    exact (Real.cos_pi_div_two_sub _).symm.trans (congrArg Real.cos (show Real.pi/2 - ((8 : ℝ) * Real.pi / 16) = ((0 : ℝ) * Real.pi / 16) by ring))
  rw [eq]
  linarith only [c0 |>.2]

private theorem s9 : Real.sin ((9 : ℝ) * Real.pi / 16) ≤ 981/1000 := by
  have eq : Real.sin ((9 : ℝ) * Real.pi / 16) = Real.cos ((1 : ℝ) * Real.pi / 16) := by
    rw [show ((1 : ℝ) * Real.pi / 16) = -(Real.pi/2 - ((9 : ℝ) * Real.pi / 16)) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  rw [eq]
  linarith only [c1 |>.2]

private theorem s10 : Real.sin ((10 : ℝ) * Real.pi / 16) ≤ 924/1000 := by
  have eq : Real.sin ((10 : ℝ) * Real.pi / 16) = Real.cos ((2 : ℝ) * Real.pi / 16) := by
    rw [show ((2 : ℝ) * Real.pi / 16) = -(Real.pi/2 - ((10 : ℝ) * Real.pi / 16)) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  rw [eq]
  linarith only [c2 |>.2]

private theorem s11 : Real.sin ((11 : ℝ) * Real.pi / 16) ≤ 832/1000 := by
  have eq : Real.sin ((11 : ℝ) * Real.pi / 16) = Real.cos ((3 : ℝ) * Real.pi / 16) := by
    rw [show ((3 : ℝ) * Real.pi / 16) = -(Real.pi/2 - ((11 : ℝ) * Real.pi / 16)) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  rw [eq]
  linarith only [c3 |>.2]

private theorem s12 : Real.sin ((12 : ℝ) * Real.pi / 16) ≤ 708/1000 := by
  have eq : Real.sin ((12 : ℝ) * Real.pi / 16) = Real.cos ((4 : ℝ) * Real.pi / 16) := by
    rw [show ((4 : ℝ) * Real.pi / 16) = -(Real.pi/2 - ((12 : ℝ) * Real.pi / 16)) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  rw [eq]
  linarith only [c4 |>.2]

private theorem s13 : Real.sin ((13 : ℝ) * Real.pi / 16) ≤ 556/1000 := by
  have eq : Real.sin ((13 : ℝ) * Real.pi / 16) = Real.cos ((5 : ℝ) * Real.pi / 16) := by
    rw [show ((5 : ℝ) * Real.pi / 16) = -(Real.pi/2 - ((13 : ℝ) * Real.pi / 16)) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  rw [eq]
  linarith only [c5 |>.2]

private theorem s14 : Real.sin ((14 : ℝ) * Real.pi / 16) ≤ 383/1000 := by
  have eq : Real.sin ((14 : ℝ) * Real.pi / 16) = Real.cos ((6 : ℝ) * Real.pi / 16) := by
    rw [show ((6 : ℝ) * Real.pi / 16) = -(Real.pi/2 - ((14 : ℝ) * Real.pi / 16)) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  rw [eq]
  linarith only [c6 |>.2]

private theorem s15 : Real.sin ((15 : ℝ) * Real.pi / 16) ≤ 196/1000 := by
  have eq : Real.sin ((15 : ℝ) * Real.pi / 16) = Real.cos ((7 : ℝ) * Real.pi / 16) := by
    rw [show ((7 : ℝ) * Real.pi / 16) = -(Real.pi/2 - ((15 : ℝ) * Real.pi / 16)) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  rw [eq]
  linarith only [c7 |>.2]

private theorem s16 : Real.sin ((16 : ℝ) * Real.pi / 16) ≤ 0/1000 := by
  have eq : Real.sin ((16 : ℝ) * Real.pi / 16) = Real.cos ((8 : ℝ) * Real.pi / 16) := by
    rw [show ((8 : ℝ) * Real.pi / 16) = -(Real.pi/2 - ((16 : ℝ) * Real.pi / 16)) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  rw [eq]
  linarith only [c8 |>.2]

noncomputable def sineUpper (i : Fin 17) : ℝ := (([0,196,383,556,708,832,924,981,1000,981,924,832,708,556,383,196,0] : List ℕ).getD i.val 0 : ℝ) / 1000

theorem sin_endpoint (i : Fin 17) : Real.sin ((i.val : ℝ) * Real.pi / 16) ≤ sineUpper i := by
  fin_cases i
  · convert s0 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s1 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s2 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s3 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s4 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s5 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s6 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s7 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s8 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s9 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s10 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s11 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s12 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s13 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s14 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s15 using 1 <;> norm_num [sineUpper, List.getD]
  · convert s16 using 1 <;> norm_num [sineUpper, List.getD]
private theorem k0 : |Real.cos ((0 : ℝ) * Real.pi / 16)| ≤ 1000/1000 := by
  apply abs_le.mpr
  constructor <;> linarith only [c0 |>.1, c0 |>.2]
private theorem k1 : |Real.cos ((1 : ℝ) * Real.pi / 16)| ≤ 981/1000 := by
  apply abs_le.mpr
  constructor <;> linarith only [c1 |>.1, c1 |>.2]
private theorem k2 : |Real.cos ((2 : ℝ) * Real.pi / 16)| ≤ 924/1000 := by
  apply abs_le.mpr
  constructor <;> linarith only [c2 |>.1, c2 |>.2]
private theorem k3 : |Real.cos ((3 : ℝ) * Real.pi / 16)| ≤ 832/1000 := by
  apply abs_le.mpr
  constructor <;> linarith only [c3 |>.1, c3 |>.2]
private theorem k4 : |Real.cos ((4 : ℝ) * Real.pi / 16)| ≤ 708/1000 := by
  apply abs_le.mpr
  constructor <;> linarith only [c4 |>.1, c4 |>.2]
private theorem k5 : |Real.cos ((5 : ℝ) * Real.pi / 16)| ≤ 556/1000 := by
  apply abs_le.mpr
  constructor <;> linarith only [c5 |>.1, c5 |>.2]
private theorem k6 : |Real.cos ((6 : ℝ) * Real.pi / 16)| ≤ 383/1000 := by
  apply abs_le.mpr
  constructor <;> linarith only [c6 |>.1, c6 |>.2]
private theorem k7 : |Real.cos ((7 : ℝ) * Real.pi / 16)| ≤ 196/1000 := by
  apply abs_le.mpr
  constructor <;> linarith only [c7 |>.1, c7 |>.2]
private theorem k8 : |Real.cos ((8 : ℝ) * Real.pi / 16)| ≤ 0/1000 := by
  apply abs_le.mpr
  constructor <;> linarith only [c8 |>.1, c8 |>.2]
private theorem k9 : |Real.cos ((9 : ℝ) * Real.pi / 16)| ≤ 196/1000 := by
  have h : Real.cos ((9 : ℝ) * Real.pi / 16) = -Real.cos ((7 : ℝ) * Real.pi / 16) := (congrArg Real.cos (show ((9 : ℝ) * Real.pi / 16) = Real.pi - ((7 : ℝ) * Real.pi / 16) by ring)).trans (Real.cos_pi_sub _)
  rw [h, abs_neg]
  apply abs_le.mpr
  constructor <;> linarith only [c7 |>.1, c7 |>.2]
private theorem k10 : |Real.cos ((10 : ℝ) * Real.pi / 16)| ≤ 383/1000 := by
  have h : Real.cos ((10 : ℝ) * Real.pi / 16) = -Real.cos ((6 : ℝ) * Real.pi / 16) := (congrArg Real.cos (show ((10 : ℝ) * Real.pi / 16) = Real.pi - ((6 : ℝ) * Real.pi / 16) by ring)).trans (Real.cos_pi_sub _)
  rw [h, abs_neg]
  apply abs_le.mpr
  constructor <;> linarith only [c6 |>.1, c6 |>.2]
private theorem k11 : |Real.cos ((11 : ℝ) * Real.pi / 16)| ≤ 556/1000 := by
  have h : Real.cos ((11 : ℝ) * Real.pi / 16) = -Real.cos ((5 : ℝ) * Real.pi / 16) := (congrArg Real.cos (show ((11 : ℝ) * Real.pi / 16) = Real.pi - ((5 : ℝ) * Real.pi / 16) by ring)).trans (Real.cos_pi_sub _)
  rw [h, abs_neg]
  apply abs_le.mpr
  constructor <;> linarith only [c5 |>.1, c5 |>.2]
private theorem k12 : |Real.cos ((12 : ℝ) * Real.pi / 16)| ≤ 708/1000 := by
  have h : Real.cos ((12 : ℝ) * Real.pi / 16) = -Real.cos ((4 : ℝ) * Real.pi / 16) := (congrArg Real.cos (show ((12 : ℝ) * Real.pi / 16) = Real.pi - ((4 : ℝ) * Real.pi / 16) by ring)).trans (Real.cos_pi_sub _)
  rw [h, abs_neg]
  apply abs_le.mpr
  constructor <;> linarith only [c4 |>.1, c4 |>.2]
private theorem k13 : |Real.cos ((13 : ℝ) * Real.pi / 16)| ≤ 832/1000 := by
  have h : Real.cos ((13 : ℝ) * Real.pi / 16) = -Real.cos ((3 : ℝ) * Real.pi / 16) := (congrArg Real.cos (show ((13 : ℝ) * Real.pi / 16) = Real.pi - ((3 : ℝ) * Real.pi / 16) by ring)).trans (Real.cos_pi_sub _)
  rw [h, abs_neg]
  apply abs_le.mpr
  constructor <;> linarith only [c3 |>.1, c3 |>.2]
private theorem k14 : |Real.cos ((14 : ℝ) * Real.pi / 16)| ≤ 924/1000 := by
  have h : Real.cos ((14 : ℝ) * Real.pi / 16) = -Real.cos ((2 : ℝ) * Real.pi / 16) := (congrArg Real.cos (show ((14 : ℝ) * Real.pi / 16) = Real.pi - ((2 : ℝ) * Real.pi / 16) by ring)).trans (Real.cos_pi_sub _)
  rw [h, abs_neg]
  apply abs_le.mpr
  constructor <;> linarith only [c2 |>.1, c2 |>.2]
private theorem k15 : |Real.cos ((15 : ℝ) * Real.pi / 16)| ≤ 981/1000 := by
  have h : Real.cos ((15 : ℝ) * Real.pi / 16) = -Real.cos ((1 : ℝ) * Real.pi / 16) := (congrArg Real.cos (show ((15 : ℝ) * Real.pi / 16) = Real.pi - ((1 : ℝ) * Real.pi / 16) by ring)).trans (Real.cos_pi_sub _)
  rw [h, abs_neg]
  apply abs_le.mpr
  constructor <;> linarith only [c1 |>.1, c1 |>.2]
private theorem k16 : |Real.cos ((16 : ℝ) * Real.pi / 16)| ≤ 1000/1000 := by
  have h : Real.cos ((16 : ℝ) * Real.pi / 16) = -Real.cos ((0 : ℝ) * Real.pi / 16) := (congrArg Real.cos (show ((16 : ℝ) * Real.pi / 16) = Real.pi - ((0 : ℝ) * Real.pi / 16) by ring)).trans (Real.cos_pi_sub _)
  rw [h, abs_neg]
  apply abs_le.mpr
  constructor <;> linarith only [c0 |>.1, c0 |>.2]
noncomputable def cosineUpper (i : Fin 17) : ℝ := (([1000,981,924,832,708,556,383,196,0,196,383,556,708,832,924,981,1000] : List ℕ).getD i.val 0 : ℝ) / 1000
theorem cos_endpoint (i : Fin 17) : |Real.cos ((i.val : ℝ) * Real.pi / 16)| ≤ cosineUpper i := by
  fin_cases i
  · convert k0 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k1 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k2 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k3 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k4 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k5 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k6 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k7 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k8 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k9 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k10 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k11 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k12 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k13 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k14 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k15 using 1 <;> norm_num [cosineUpper, List.getD]
  · convert k16 using 1 <;> norm_num [cosineUpper, List.getD]

theorem intervals (i : Fin 16) (x : ℝ)
    (hx : ((i.val : ℝ) * Real.pi / 16) ≤ x)
    (hx' : x ≤ ((i.succ.val : ℝ) * Real.pi / 16)) :
    |Real.sin x| ≤ max (sineUpper i.castSucc) (sineUpper i.succ) ∧
    |Real.cos x| ≤ max (cosineUpper i.castSucc) (cosineUpper i.succ) := by
  let a := (i.val : ℝ) * Real.pi / 16
  let b := (i.succ.val : ℝ) * Real.pi / 16
  have ia : (0:ℝ) ≤ i.val := by positivity
  have ib : (i.succ.val : ℝ) ≤ 16 := by exact_mod_cast (show i.succ.val ≤ 16 by omega)
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have bπ : b ≤ Real.pi := by
    change (i.succ.val : ℝ)*Real.pi/16 ≤ _
    linarith only [mul_le_mul_of_nonneg_right ib Real.pi_pos.le]
  change a ≤ x at hx
  change x ≤ b at hx'
  have xa := a0.trans hx
  have xb := hx'.trans bπ
  have ab := hx.trans hx'
  constructor
  · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi xa xb)]
    by_cases hi : i.val < 8
    · have hval : (i.succ.val : ℝ) ≤ 8 := by exact_mod_cast (show i.val + 1 ≤ 8 by omega)
      have hb : b ≤ Real.pi/2 := by
        change (i.succ.val : ℝ)*Real.pi/16 ≤ _
        linarith only [mul_le_mul_of_nonneg_right hval Real.pi_pos.le]
      exact ((Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos],hx'.trans hb⟩
        ⟨by linarith [Real.pi_pos],hb⟩ hx').trans (sin_endpoint i.succ)).trans (le_max_right _ _)
    · have hval : (8:ℝ) ≤ i.val := by exact_mod_cast (show 8 ≤ i.val by omega)
      have ha : Real.pi/2 ≤ a := by
        dsimp [a]
        linarith only [mul_le_mul_of_nonneg_right hval Real.pi_pos.le]
      have h := Real.strictMonoOn_sin.monotoneOn
        (show Real.pi-x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],by linarith⟩)
        (show Real.pi-a ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],by linarith⟩)
        (show Real.pi-x ≤ Real.pi-a by linarith)
      rw [Real.sin_pi_sub,Real.sin_pi_sub] at h
      exact (h.trans (sin_endpoint i.castSucc)).trans (le_max_left _ _)
  · have hxa := Real.strictAntiOn_cos.antitoneOn ⟨a0,ab.trans bπ⟩ ⟨xa,xb⟩ hx
    have hbx := Real.strictAntiOn_cos.antitoneOn ⟨xa,xb⟩ ⟨xa.trans hx',bπ⟩ hx'
    apply abs_le.mpr
    constructor
    · have h := (abs_le.mp (cos_endpoint i.succ)).1
      exact (neg_le_neg (le_max_right _ _)).trans (h.trans hbx)
    · exact (hxa.trans (abs_le.mp (cos_endpoint i.castSucc)).2).trans (le_max_left _ _)

end AetherTrigGrid


open MeasureTheory
namespace SuperResolution
theorem aetherAnyCoefficients (fc : ℕ) (hfc : 128 ≤ fc) (hev : Even fc)
    (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1)
    (hsep : ENNReal.ofReal (1 / ((fc:ℝ)/2+1)) ≤ minSep (circlePts T))
    (v : ℝ → ℂ) (hv : ∀ t ∈ T, ‖v t‖ = 1) (α β : ℝ → ℂ) (hcoeff : IsInterpCoeff fc T v α β) :
    ∀ t ∈ T, ‖α t - v t‖ ≤ 8.824e-3 ∧ ((fc:ℝ)/2+1)*‖β t‖ ≤ 0.01647 := by
  classical
  let S : List ℕ := [0,196,383,556,708,832,924,981,1000,981,924,832,708,556,383,196,0]
  let C : List ℕ := [1000,981,924,832,708,556,383,196,0,196,383,556,708,832,924,981,1000]
  let caps : List (ℕ × ℕ × ℕ) := [(2806,29537,379545),(316,2566,26367),(78,576,5344),(28,194,1709)]
  suffices bin_budget : ∀ (j : Fin 4) (i : Fin 16),
      let X : ℚ := j.val + 1 + (i.val : ℚ)/16
      let s : ℚ := (max (S.getD i.val 0) (S.getD (i.val+1) 0) : ℕ)/1000
      let c : ℚ := (max (C.getD i.val 0) (C.getD (i.val+1) 0) : ℕ)/1000
      let a := s^4
      let p : ℚ := 22/7
      let d := 4*p*s^3*c
      let e := 4*p^2*max (3*s^2*c^2) a
      let B := (31/10*X)^4
      let r := caps.getD j.val (0,0,0)
      a/B ≤ (r.1 : ℚ)/1000000 ∧ (d+4*a/X)/B ≤ (r.2.1 : ℚ)/1000000 ∧
      (e+8*d/X+(20/X^2+4*p^2/65^2)*a)/B ≤ (r.2.2 : ℚ)/1000000 by
    have ke : (fun s : ℝ => kernel fc (-s)) = kernel fc := by
      funext s
      simp [kernel, mul_neg, Real.sin_neg]
    have kd : deriv (kernel fc) 0 = 0 := by
      have hd := deriv_comp_neg (kernel fc) (0 : ℝ)
      rw [ke, neg_zero] at hd
      linarith only [hd]
    obtain ⟨n, hn⟩ := hev
    have hf : (fc : ℝ) / 2 = (n : ℝ) := by rw [hn]; push_cast; ring
    let P : Polynomial ℝ := (Polynomial.Chebyshev.U ℝ (n : ℤ) *
      Polynomial.C (((n : ℝ) + 1)⁻¹)) ^ 4
    have hm : (n : ℝ) + 1 ≠ 0 := by positivity
    have represent : kernel fc = fun t => P.eval (Real.cos (Real.pi * t)) := by
      clear * - hf hm
      funext t
      simp only [P, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, kernel, hf]
      split_ifs with hs
      · have hc := Real.sin_sq_add_cos_sq (Real.pi * t)
        rw [hs] at hc
        rcases (sq_eq_one_iff).mp (by linarith only [hc] : Real.cos (Real.pi * t) ^ 2 = 1) with e | e
        · simp [e, Polynomial.Chebyshev.U_eval_one, hm]
        · rw [e, Polynomial.Chebyshev.U_eval_neg_one]
          rcases Int.units_eq_one_or ((n : ℤ).negOnePow) with h | h <;> simp [h, hm] <;> field_simp <;> ring
      · congr 1
        have hu := Polynomial.Chebyshev.U_real_cos (Real.pi * t) (n : ℤ)
        push_cast at hu
        rw [mul_assoc, ← hu]
        field_simp
    have angle (t : ℝ) : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have slope : deriv (kernel fc) = fun t =>
        P.derivative.eval (Real.cos (Real.pi * t)) * (-Real.sin (Real.pi * t) * Real.pi) := by
      rw [represent]
      funext t
      exact ((P.hasDerivAt _).comp t ((angle t).cos)).deriv
    have curvature : deriv (deriv (kernel fc)) 0 =
        -(Real.pi ^ 2 / 3) * fc * (fc + 4) := by
      clear * - slope angle hn hm
      rw [slope]
      have hh := (((P.derivative.hasDerivAt _).comp 0 ((angle 0).cos)).mul
        (((angle 0).sin.neg).mul_const Real.pi)).deriv
      refine hh.trans ?_
      simp [Function.comp_apply, P, Polynomial.derivative_pow, Polynomial.derivative_mul,
        Polynomial.Chebyshev.derivative_U_eval_one_eq_div, Polynomial.Chebyshev.U_eval_one, hn]
      field_simp
      ring
    let m : ℝ := (fc : ℝ)/2+1
    have mm65 : 65 ≤ m := by dsimp [m]; linarith only [show (128:ℝ) ≤ fc by exact_mod_cast hfc]
    have mm : 0 < m := by linarith only [mm65]
    let jet (k : ℕ) (y : ℝ) :=
      if k=0 then kernel fc y else if k=1 then m⁻¹ * deriv (kernel fc) y
      else m⁻¹^2 * deriv (deriv (kernel fc)) y
    have scaled_bounds {a b : ℝ} (ha : a ≤ 1 + 0.0073 * a + 0.077 * b)
        (hb : 12 * b ≤ 0.077 * a) :
        0.0073 * a + 0.077 * b ≤ 8.824e-3 ∧ 2 * b ≤ 3.294e-2 := by
      clear * - ha hb
      constructor <;> linarith
    let E := ↥T → ℂ
    have block_solve (L : (E × E) →ₗ[ℂ] (E × E))
        (h₀ : ∀ z, ‖z.1 - (L z).1‖ ≤ 0.0073 * ‖z.1‖ + 0.077 * ‖z.2‖)
        (h₁ : ∀ z, (L z).2 = 0 → 12 * ‖z.2‖ ≤ 0.077 * ‖z.1‖)
        (w : E) (hw : ‖w‖ ≤ 1) :
        ∀ z, L z = (w, 0) → ‖z.1 - w‖ ≤ 8.824e-3 ∧ 2 * ‖z.2‖ ≤ 3.294e-2 := by
      clear * - h₀ h₁ w hw scaled_bounds
      intro z hz
      have h := h₀ z
      rw [hz] at h
      change ‖z.1 - w‖ ≤ _ at h
      have k := h₁ z (by rw [hz])
      have tr := norm_add_le (z.1 - w) w
      rw [sub_add_cancel] at tr
      obtain ⟨ha, hb⟩ := scaled_bounds (by linarith only [tr,h,hw] : ‖z.1‖ ≤ 1 + 0.0073 * ‖z.1‖ +
        0.077 * ‖z.2‖) k
      exact ⟨h.trans ha, hb⟩
    let ext (z : E) (s : ℝ) := if h : s ∈ T then z ⟨s,h⟩ else 0
    let D (k : ℕ) : E →ₗ[ℂ] E := {
      toFun := fun z t => ∑ s ∈ T, ext z s * (jet k (t.val-s) : ℂ)
      map_add' := by
        intro a b
        funext t
        change _ = (∑ s ∈ T, ext a s * (jet k (t.val-s) : ℂ)) + ∑ s ∈ T, ext b s * (jet k (t.val-s) : ℂ)
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        simp [ext,E,hi,add_mul]
      map_smul' := by
        intro c a
        funext t
        change _ = c * ∑ s ∈ T, ext a s * (jet k (t.val-s) : ℂ)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp [ext,E,hi,mul_assoc] }
    let R (k : ℕ) := if k=0 then (0.0073:ℝ) else if k=1 then 0.077 else 0.92
    have residual (k : ℕ) (row : ∀ t ∈ T, ∑ s ∈ T.erase t, |jet k (t-s)| ≤ R k)
        (z : E) : ‖D k z - (jet k 0 : ℂ) • z‖ ≤ R k * ‖z‖ := by
      clear * - row
      have hr : 0 ≤ R k := by dsimp [R]; split_ifs <;> norm_num
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hr (norm_nonneg _))).mpr
      intro t
      change ‖(∑ s ∈ T, ext z s * (jet k (t.val-s) : ℂ)) - (jet k 0 : ℂ)*z t‖ ≤ _
      rw [← Finset.sum_erase_add _ _ t.property]
      simp only [sub_self,ext,dif_pos t.property]
      rw [mul_comm (z t),add_sub_cancel_right]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ s ∈ T.erase t.val, |jet k (t.val-s)| * ‖z‖ := by
          apply Finset.sum_le_sum
          intro s hs
          simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
            dif_pos (Finset.mem_of_mem_erase hs)]
          rw [mul_comm]
          gcongr
          exact norm_le_pi_norm z _
        _ = _ * ‖z‖ := (Finset.sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (row t t.property) (norm_nonneg _)
    let L := ((D 0).comp (LinearMap.fst ℂ E E) + (D 1).comp (LinearMap.snd ℂ E E)).prod
      ((D 1).comp (LinearMap.fst ℂ E E) + (D 2).comp (LinearMap.snd ℂ E E))
    have diagonal : 12.92 ≤ |jet 2 0| := by
      clear * - curvature mm65 mm
      have ef : (fc:ℝ) = 2*(m-1) := by dsimp [m]; ring
      have p2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) Real.pi_gt_d2.le 2
      have m2 : 65^2 ≤ m^2 := by gcongr
      have ms := mul_le_mul_of_nonneg_left p2 (show 0 ≤ m^2-1 by linarith only [m2])
      simp only [jet,if_neg (by decide : ¬2=0),if_neg (by decide : ¬2=1),curvature]
      refine le_trans ?_ (neg_le_abs _)
      rw [ef]
      field_simp
      linarith only [ms,m2]
    have from_rows (row : ∀ k t, t ∈ T → ∑ s ∈ T.erase t, |jet k (t-s)| ≤ R k) :
        ∀ z : E × E, L z = ((fun i : ↥T => v i.val),0) →
          ‖z.1 - fun i : ↥T => v i.val‖ ≤ 8.824e-3 ∧ 2*‖z.2‖ ≤ 3.294e-2 := by
      clear * - residual diagonal block_solve row kd hv
      have d0 (a : E) : ‖D 0 a - a‖ ≤ 0.0073*‖a‖ := by
        simpa [jet,R,kernel] using residual 0 (row 0) a
      have d1 (a : E) : ‖D 1 a‖ ≤ 0.077*‖a‖ := by
        simpa [jet,R,kd] using residual 1 (row 1) a
      apply block_solve L
      · intro z
        change ‖z.1-(D 0 z.1 + D 1 z.2)‖ ≤ _
        rw [← sub_sub]
        exact (norm_sub_le ..).trans (add_le_add ((norm_sub_rev ..).le.trans (d0 _)) (d1 _))
      · intro z hz
        change D 1 z.1 + D 2 z.2 = 0 at hz
        have h2 := residual 2 (row 2) z.2
        change _ ≤ 0.92*‖z.2‖ at h2
        have tri := norm_sub_le (D 2 z.2) (D 2 z.2 - (jet 2 0 : ℂ) • z.2)
        rw [sub_sub_cancel,norm_smul,Complex.norm_real,Real.norm_eq_abs] at tri
        have ne : D 2 z.2 = -(D 1 z.1) := by linear_combination hz
        rw [ne,norm_neg] at tri
        rw [ne] at h2
        linarith only [tri,h2,d1 z.1,mul_le_mul_of_nonneg_right diagonal (norm_nonneg z.2)]
      · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun t => (hv t t.property).le
    suffices row : ∀ k t, t ∈ T → ∑ s ∈ T.erase t, |jet k (t-s)| ≤ R k by
      let z : E × E := (fun i => α i.val, fun i => (m:ℂ)*β i.val)
      have mc : (m:ℂ) ≠ 0 := by exact_mod_cast mm.ne'
      have hz : L z = ((fun i : ↥T => v i.val),0) := by
        apply Prod.ext
        · funext i
          change (D 0 z.1) i + (D 1 z.2) i = v i.val
          rw [← (hcoeff i.val i.property).1]
          change (∑ s ∈ T, _) + (∑ s ∈ T, _) = ∑ s ∈ T, _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro s hs
          simp [jet,z,ext,hs,mc]
          <;> field_simp <;> ring
        · funext i
          change (D 1 z.1) i + (D 2 z.2) i = 0
          have hzero : ((m:ℂ)⁻¹) * dualPolyDeriv fc T α β i.val = 0 := by rw [(hcoeff i.val i.property).2,mul_zero]
          rw [← hzero]
          change (∑ s ∈ T, _) + (∑ s ∈ T, _) = _ * ∑ s ∈ T, _
          rw [← Finset.sum_add_distrib,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s hs
          simp [jet,z,ext,hs,mc]
          <;> field_simp <;> ring
      obtain ⟨ha,hb⟩ := from_rows row z hz
      intro t ht
      let i : ↥T := ⟨t,ht⟩
      have aa := (norm_le_pi_norm (z.1 - fun i : ↥T => v i.val) i).trans ha
      have bb := norm_le_pi_norm z.2 i
      change ‖(m:ℂ)*β t‖ ≤ _ at bb
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mm] at bb
      exact ⟨aa,by change m*‖β t‖ ≤ _; linarith only [bb,hb]⟩
    clear from_rows diagonal residual L D ext block_solve E scaled_bounds curvature slope represent P
    have den_lower (m x d : ℝ) (hm65 : 65 ≤ m) (hd : 0 < d) (hdh : d ≤ 5)
        (hdx : d ≤ x) (hxm : x ≤ m/2) :
        3.1*d ≤ m*Real.sin (Real.pi*x/m) ∧ 2*x ≤ m*Real.sin (Real.pi*x/m) := by
      clear * - hm65 hd hdh hdx hxm
      have mm : 0 < m := by linarith only [hm65]
      have hx : 0 < x := hd.trans_le hdx
      let u := Real.pi*d/m
      have hu : 0 < u := by dsimp [u]; positivity
      have um : u*m = Real.pi*d := div_mul_cancel₀ _ mm.ne'
      have us : u ≤ 1/4 := by
        apply (div_le_iff₀ mm).mpr
        linarith only [hdh,hm65,mul_lt_mul_of_pos_right Real.pi_lt_d2 hd]
      have cub := Real.sin_gt_sub_cube hu
      have u3 : u^3 ≤ (1/4 : ℝ)^2*u := by
        linarith only [mul_nonneg (sub_nonneg.mpr us) (mul_nonneg hu.le (by linarith only [hu] : 0 ≤ 1/4 + u))]
      have line : 0.989*u ≤ Real.sin u := by linarith only [hu,cub,u3]
      have xt : Real.pi*x/m ≤ Real.pi/2 := (div_le_iff₀ mm).mpr (by
        linarith only [mul_le_mul_of_nonneg_left hxm Real.pi_pos.le])
      have mono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hu,Real.pi_pos] : -(Real.pi/2) ≤ u)
        xt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdx Real.pi_pos.le) mm.le)
      constructor
      · linarith only [hd,mul_le_mul_of_nonneg_left (line.trans mono) mm.le,
          mul_lt_mul_of_pos_right Real.pi_gt_d2 hd, congrArg (fun y : ℝ => 0.989*y) um]
      · have ch := Real.mul_le_sin (by positivity : 0 ≤ Real.pi*x/m) xt
        have q := mul_le_mul_of_nonneg_right ch mm.le
        calc
          2*x = (2/Real.pi*(Real.pi*x/m))*m := by field_simp
          _ ≤ Real.sin (Real.pi*x/m)*m := q
          _ = _ := mul_comm _ _
    have tail (z : ℝ) (hz : 0 < z) (N : ℕ) :
        (∑ j ∈ Finset.range N, 1/(z+j+1)^4) ≤ 1/(3*z^3)-1/(3*(z+N)^3) := by
      clear * - hz
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        push_cast
        have pos : 0 < z + N := by positivity
        have step (y : ℝ) (hy : 0 < y) :
            1/(y+1)^4 ≤ 1/(3*y^3) - 1/(3*(y+1)^3) := by
          field_simp
          linarith only [hy,sq_nonneg y,pow_pos hy 3]
        rw [← add_assoc]; linarith only [ih,step (z+N) pos]
    have den_log {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (hx' : x ≤ m/2) :
        0 ≤ Real.pi * Real.cos (Real.pi*x/m) ∧
        x*(Real.pi * Real.cos (Real.pi*x/m)) ≤ m*Real.sin (Real.pi*x/m) := by
      clear * - hm hx hx'
      let u := Real.pi*x/m
      have hu : 0 < u := by dsimp [u]; positivity
      have hh : u ≤ Real.pi/2 := (div_le_iff₀ hm).mpr (by
        linarith only [mul_le_mul_of_nonneg_left hx' Real.pi_pos.le])
      have hc := Real.cos_nonneg_of_mem_Icc (show u ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
        ⟨by linarith only [hu,Real.pi_pos],hh⟩)
      have uu : u * Real.cos u ≤ Real.sin u := by
        rcases hh.lt_or_eq with h|h
        · have htan := Real.le_tan hu.le h
          rw [Real.tan_eq_sin_div_cos] at htan
          exact (le_div_iff₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hu,Real.pi_pos],h⟩)).mp htan
        · simp [h]
      refine ⟨mul_nonneg Real.pi_pos.le hc, ?_⟩
      calc
        x*(Real.pi * Real.cos u) = m*(u*Real.cos u) := by dsimp [u]; field_simp
                                                           <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left uu hm.le
    have inverse_four (f g : ℝ → ℝ) (c x : ℝ)
        (df : ∀ y, HasDerivAt f (g y) y) (dg : HasDerivAt g (-c^2*f x) x)
        (hx : f x ≠ 0) :
        let B := fun y => 1 / f y ^ 4
        deriv B x = -4*g x / f x^5 ∧
        deriv (deriv B) x = 20*g x^2 / f x^6 + 4*c^2 / f x^4 := by
      clear * - df dg hx
      let B := fun y => 1 / f y ^ 4
      have first (y : ℝ) (hy : f y ≠ 0) : deriv B y = -4*g y / f y^5 := by
        have h := ((hasDerivAt_const y (1:ℝ)).div ((df y).pow 4) (pow_ne_zero 4 hy)).deriv
        refine h.trans ?_
        simp only [Pi.pow_apply]
        field_simp
        ring
      refine ⟨first x hx, ?_⟩
      have ev : deriv B =ᶠ[nhds x] (fun y => -4*g y / f y^5) :=
        ((df x).continuousAt.eventually_ne hx).mono (fun y hy => first y hy)
      rw [show deriv (deriv B) x = deriv (fun y => -4*g y / f y^5) x from ev.deriv_eq]
      refine (((dg.const_mul (-4)).div ((df x).pow 5) (pow_ne_zero 5 hx)).deriv).trans ?_
      simp only [Pi.pow_apply]
      field_simp
      ring
    have num_four (x : ℝ) :
        let A := fun y => Real.sin (Real.pi*y)^4
        let s := Real.sin (Real.pi*x)
        let c := Real.cos (Real.pi*x)
        deriv A x = 4*Real.pi*s^3*c ∧
        deriv (deriv A) x = 4*Real.pi^2*(3*s^2*c^2-s^4) := by
      clear * - angle
      let A := fun y => Real.sin (Real.pi*y)^4
      have f : deriv A = fun y => 4*Real.pi*Real.sin (Real.pi*y)^3*Real.cos (Real.pi*y) := by
        funext y
        exact (((angle y).sin.pow 4).deriv).trans (by ring)
      refine ⟨congrFun f x, ?_⟩
      change deriv (deriv A) x = _
      rw [f]
      exact (((((angle x).sin.pow 3).const_mul (4*Real.pi)).mul (angle x).cos).deriv).trans (by simp only [Pi.pow_apply]; ring)
    have inv_bounds {x F G c : ℝ} (hx : 0 < x) (hF : 0 < F) (hG : 0 ≤ G)
        (hlog : x*G ≤ F) :
        |-4*G/F^5| ≤ 4/x*(1/F^4) ∧
        |20*G^2/F^6+4*c^2/F^4| ≤ (20/x^2+4*c^2)*(1/F^4) := by
      clear * - hx hF hG hlog
      have hg : 0 ≤ G/F := by positivity
      have hh : G/F ≤ 1/x := by
        apply (div_le_div_iff₀ hF hx).mpr
        linarith
      have b : 0 ≤ 1/F^4 := by positivity
      constructor
      · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hG) (by positivity) : -4*G/F^5 ≤ 0)]
        calc
          _ = (4*(G/F))*(1/F^4) := by field_simp <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linear_combination (norm := ring_nf) 4*hh <;> norm_num) b
      · rw [abs_of_nonneg (by positivity : 0 ≤ 20*G^2/F^6+4*c^2/F^4)]
        calc
          _ = (20*(G/F)^2+4*c^2)*(1/F^4) := by field_simp <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by
            have hs := pow_le_pow_left₀ hg hh 2
            linear_combination (norm := ring_nf) 20*hs <;> norm_num) b
    have phase_bin (j : ℕ) (i : Fin 16) (x : ℝ)
        (lo : (i.val : ℝ)/16 ≤ x-j) (hi : x-j ≤ (i.succ.val : ℝ)/16) :
        |Real.sin (Real.pi*x)| ≤ max (AetherTrigGrid.sineUpper i.castSucc) (AetherTrigGrid.sineUpper i.succ) ∧
        |Real.cos (Real.pi*x)| ≤ max (AetherTrigGrid.cosineUpper i.castSucc) (AetherTrigGrid.cosineUpper i.succ) := by
      clear * - lo hi
      have b := AetherTrigGrid.intervals i (Real.pi*(x-j))
        (by linarith only [mul_le_mul_of_nonneg_left lo Real.pi_pos.le])
        (by linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le])
      rw [show Real.pi*x = Real.pi*(x-j) + j*Real.pi by ring,
        Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi]
      simpa [abs_mul, abs_pow] using b
    let H (x : ℝ) := kernel fc (m⁻¹*x)
    let A (y : ℝ) := Real.sin (Real.pi*y)^4
    let F (y : ℝ) := m*Real.sin ((Real.pi/m)*y)
    let G (y : ℝ) := Real.pi*Real.cos ((Real.pi/m)*y)
    let B (y : ℝ) := 1/F y^4
    have Fder (x : ℝ) : HasDerivAt F (G x) x := by
      have line : HasDerivAt (fun y : ℝ => (Real.pi/m)*y) (Real.pi/m) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.pi/m)
      exact (show G x = m*(Real.cos (Real.pi/m*x)*(Real.pi/m)) by dsimp [G]; field_simp <;> ring) ▸ line.sin.const_mul m
    have Gder (x : ℝ) : HasDerivAt G (-(Real.pi/m)^2*F x) x := by
      have line : HasDerivAt (fun y : ℝ => (Real.pi/m)*y) (Real.pi/m) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.pi/m)
      exact (show -(Real.pi/m)^2*F x = Real.pi*(-Real.sin (Real.pi/m*x)*(Real.pi/m)) by dsimp [F]; field_simp <;> ring) ▸ line.cos.const_mul Real.pi
    have Hprod {x : ℝ} (hx : F x ≠ 0) : H =ᶠ[nhds x] A*B := by
      filter_upwards [(Fder x).continuousAt.eventually_ne hx] with y hy
      have ns : Real.sin (Real.pi * (m⁻¹*y)) ≠ 0 := by
        intro h
        apply hy
        simp [F, show Real.pi/m*y = Real.pi*(m⁻¹*y) by ring, h]
      simp only [H,kernel,ns,if_false,Pi.mul_apply,A,B,F]
      change (Real.sin (m*Real.pi*(m⁻¹*y))/(m*Real.sin (Real.pi*(m⁻¹*y))))^4 = _
      rw [show m*Real.pi*(m⁻¹*y) = Real.pi*y by field_simp,
        show Real.pi*(m⁻¹*y) = Real.pi/m*y by ring, div_pow]
      ring
    have Hjets {x : ℝ} (hx : F x ≠ 0) :
        H x = A x*B x ∧ deriv H x = deriv A x*B x + A x*deriv B x ∧
        deriv (deriv H) x = deriv (deriv A) x*B x +
          2*deriv A x*deriv B x + A x*deriv (deriv B) x := by
      have h := Hprod hx
      have ca : ContDiffAt ℝ 2 A x := by dsimp [A]; fun_prop
      have cb : ContDiffAt ℝ 2 B x := by dsimp [B,F]; fun_prop (disch := exact pow_ne_zero 4 hx)
      refine ⟨h.eq_of_nhds, h.deriv_eq.trans (by
        rw [deriv_mul (ca.differentiableAt (by decide)) (cb.differentiableAt (by decide))]), h.deriv.deriv_eq.trans ?_⟩
      have dd := iteratedDeriv_mul ca cb
      simp [Finset.sum_range_succ, iteratedDeriv_succ] at dd
      linarith only [dd]
    clear angle
    let p : ℝ := 22/7
    have hp : Real.pi ≤ p := by dsimp [p]; linarith only [Real.pi_lt_d4]
    have num_caps {x s c : ℝ} (hs : |Real.sin (Real.pi*x)| ≤ s)
        (hc : |Real.cos (Real.pi*x)| ≤ c) :
        |A x| ≤ s^4 ∧ |deriv A x| ≤ 4*p*s^3*c ∧
        |deriv (deriv A) x| ≤ 4*p^2*max (3*s^2*c^2) (s^4) := by
      clear * - hs hc hp num_four
      obtain ⟨h1,h2⟩ := num_four x
      change deriv A x = _ at h1
      change deriv (deriv A) x = _ at h2
      have a0 : 0 ≤ s := (abs_nonneg _).trans hs
      have c0 : 0 ≤ c := (abs_nonneg _).trans hc
      have p0 := Real.pi_pos
      have sa : |A x| ≤ s^4 := by
        dsimp [A]; rw [abs_pow]; gcongr
      refine ⟨sa, ?_, ?_⟩
      · rw [h1]
        simp only [abs_mul, abs_pow, abs_of_pos Real.pi_pos, show |(4:ℝ)| = 4 by norm_num]
        gcongr <;> norm_num
      · rw [h2, abs_mul]
        have bound : |3*Real.sin (Real.pi*x)^2*Real.cos (Real.pi*x)^2 - Real.sin (Real.pi*x)^4|
            ≤ max (3*s^2*c^2) (s^4) := by
          have b : 3*Real.sin (Real.pi*x)^2*Real.cos (Real.pi*x)^2 ≤ 3*s^2*c^2 := by
            simpa only [sq_abs] using (show 3*|Real.sin (Real.pi*x)|^2*|Real.cos (Real.pi*x)|^2
              ≤ 3*s^2*c^2 from by gcongr)
          have a : Real.sin (Real.pi*x)^4 ≤ s^4 := (le_abs_self _).trans sa
          exact abs_le.mpr ⟨by linarith [le_max_right (3*s^2*c^2) (s^4),
            show 0 ≤ 3*Real.sin (Real.pi*x)^2*Real.cos (Real.pi*x)^2 by positivity],
            by linarith [le_max_left (3*s^2*c^2) (s^4), pow_nonneg (sq_nonneg (Real.sin (Real.pi*x))) 2,
              show 0 ≤ Real.sin (Real.pi*x)^4 by positivity]⟩
        rw [abs_of_nonneg (by positivity : 0 ≤ 4*Real.pi^2)]
        gcongr
    have den_caps {x X L : ℝ} (hX : 0 < X) (hXx : X ≤ x) (hxm : x ≤ m/2)
        (hL : 0 < L) (hl : L ≤ F x) :
        |B x| ≤ 1/L^4 ∧ |deriv B x| ≤ 4/X*(1/L^4) ∧
        |deriv (deriv B) x| ≤ (20/X^2 + 4*p^2/65^2)*(1/L^4) := by
      clear * - hX hXx hxm hL hl mm mm65 hp inverse_four Fder Gder inv_bounds den_log
      have hF := hL.trans_le hl
      have hx := hX.trans_le hXx
      obtain ⟨hg,hg'⟩ := den_log mm hx hxm
      rw [show Real.pi*x/m = Real.pi/m*x by ring] at hg hg'
      have v := inv_bounds (c := Real.pi/m) hx hF hg hg'
      obtain ⟨h1,h2⟩ := inverse_four F G (Real.pi/m) x Fder (Gder x) hF.ne'
      change deriv B x = _ at h1
      change deriv (deriv B) x = _ at h2
      have b : 1/(F x)^4 ≤ 1/L^4 := by gcongr
      have w : Real.pi/m ≤ p/65 := by gcongr
      refine ⟨(abs_of_nonneg (show 0 ≤ B x by dsimp [B]; positivity)).le.trans b, ?_, ?_⟩
      · rw [h1]; exact v.1.trans (by gcongr)
      · rw [h2]
        refine v.2.trans ?_
        rw [show 4*p^2/65^2 = 4*(p/65)^2 by ring]
        gcongr
    have envelope {x X L s c : ℝ} (hX : 0 < X) (hXx : X ≤ x) (hxm : x ≤ m/2)
        (hL : 0 < L) (hl : L ≤ F x) (hs : |Real.sin (Real.pi*x)| ≤ s)
        (hc : |Real.cos (Real.pi*x)| ≤ c) :
        let a := s^4
        let d := 4*p*s^3*c
        let e := 4*p^2*max (3*s^2*c^2) a
        |H x| ≤ a/L^4 ∧ |deriv H x| ≤ (d+4*a/X)/L^4 ∧
        |deriv (deriv H) x| ≤ (e+8*d/X+(20/X^2+4*p^2/65^2)*a)/L^4 := by
      clear * - hX hXx hxm hL hl hs hc hp num_caps den_caps Hjets
      dsimp only
      have ps : 0 ≤ p := Real.pi_pos.le.trans hp
      have ss := (abs_nonneg _).trans hs
      have cs := (abs_nonneg _).trans hc
      obtain ⟨a0,a1,a2⟩ := num_caps hs hc
      obtain ⟨b0,b1,b2⟩ := den_caps hX hXx hxm hL hl
      obtain ⟨v0,v1,v2⟩ := Hjets (hL.trans_le hl).ne'
      rw [v0,v1,v2]
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_mul, div_eq_mul_one_div]
        exact mul_le_mul a0 b0 (abs_nonneg _) (by positivity)
      · refine (abs_add_le ..).trans ?_
        simp only [abs_mul]
        calc
          _ ≤ (4*p*s^3*c)*(1/L^4)+s^4*(4/X*(1/L^4)) := by gcongr
          _ = _ := by ring
      · refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) (le_refl _)).trans ?_)
        simp only [abs_mul, show |(2:ℝ)| = 2 by norm_num]
        calc
          _ ≤ (4*p^2*max (3*s^2*c^2) (s^4))*(1/L^4) +
              2*(4*p*s^3*c)*(4/X*(1/L^4)) +
              s^4*((20/X^2+4*p^2/65^2)*(1/L^4)) := by gcongr
          _ = _ := by ring
    clear Hjets num_caps den_caps den_log inverse_four num_four inv_bounds Fder Gder Hprod
    have near_bin (j : Fin 4) (i : Fin 16) (x : ℝ)
        (lo : (i.val : ℝ)/16 ≤ x-(j.val+1)) (hi : x-(j.val+1) ≤ (i.succ.val : ℝ)/16)
        (hxm : x ≤ m/2) :
        let r := caps.getD j.val (0,0,0)
        |H x| ≤ (r.1 : ℝ)/1000000 ∧ |deriv H x| ≤ (r.2.1 : ℝ)/1000000 ∧
        |deriv (deriv H) x| ≤ (r.2.2 : ℝ)/1000000 := by
      clear * - lo hi hxm phase_bin bin_budget den_lower mm65 envelope
      let X : ℝ := j.val + 1 + (i.val : ℝ)/16
      let sn := max (S.getD i.val 0) (S.getD (i.val+1) 0)
      let cn := max (C.getD i.val 0) (C.getD (i.val+1) 0)
      let u : ℝ := sn/1000
      let w : ℝ := cn/1000
      have b := phase_bin (j.val+1) i x (by push_cast; exact lo) (by push_cast; exact hi)
      have co (a b : ℕ) : max ((a:ℝ)/1000) ((b:ℝ)/1000) = (max a b : ℕ)/1000 := by
        rw [Nat.cast_max, max_div_div_right (by norm_num : (0:ℝ) ≤ 1000)]
      change |Real.sin (Real.pi*x)| ≤ max ((S.getD i.val 0 : ℝ)/1000) ((S.getD (i.val+1) 0 : ℝ)/1000) ∧
        |Real.cos (Real.pi*x)| ≤ max ((C.getD i.val 0 : ℝ)/1000) ((C.getD (i.val+1) 0 : ℝ)/1000) at b
      simp only [co] at b
      have x0 : 0 < X := by dsimp [X]; positivity
      have x5 : X ≤ 5 := by
        dsimp [X]
        linarith only [show (j.val:ℝ) ≤ 3 by exact_mod_cast (show j.val ≤ 3 by omega),
          show (i.val:ℝ) ≤ 15 by exact_mod_cast (show i.val ≤ 15 by omega)]
      have xx : X ≤ x := by dsimp [X]; linarith only [lo]
      have de := (den_lower m x X mm65 x0 x5 xx hxm).1
      rw [show Real.pi*x/m = Real.pi/m*x by ring] at de
      obtain ⟨v0,v1,v2⟩ := envelope x0 xx hxm (show 0 < 3.1*X by positivity) de b.1 b.2
      obtain ⟨r0,r1,r2⟩ := bin_budget j i
      refine ⟨v0.trans ?_,v1.trans ?_,v2.trans ?_⟩
      all_goals dsimp only [X,p,sn,cn] 
      all_goals rw [show (3.1:ℝ) = 31/10 by norm_num]
      · have h := (Rat.cast_le (K := ℝ)).mpr r0
        push_cast at h ⊢
        exact h
      · have h := (Rat.cast_le (K := ℝ)).mpr r1
        push_cast at h ⊢
        exact h
      · have h := (Rat.cast_le (K := ℝ)).mpr r2
        push_cast at h ⊢
        exact h
    clear bin_budget phase_bin
    let tail0 : ℝ := 1
    let tail1 : ℝ := 4*p+4/5
    let tail2 : ℝ := 12*p^2+32*p/5+20/25+4*p^2/65^2
    let cap (k j : ℕ) : ℝ :=
      let r := caps.getD (j-1) (0,0,0)
      if j=0 then 0 else if j<5 then
        ((if k=0 then r.1 else if k=1 then r.2.1 else r.2.2 : ℕ) : ℝ)/1000000
      else (if k=0 then tail0 else if k=1 then tail1 else tail2)/(16*(j:ℝ)^4)
    have cap_nonneg (k j : ℕ) : 0 ≤ cap k j := by
      dsimp [cap,tail0,tail1,tail2,p]
      split_ifs <;> positivity
    have bin_all {x : ℝ} (hx : 1 ≤ x) (hxm : x ≤ m/2) :
        |H x| ≤ cap 0 ⌊x⌋₊ ∧ |deriv H x| ≤ cap 1 ⌊x⌋₊ ∧
        |deriv (deriv H) x| ≤ cap 2 ⌊x⌋₊ := by
      clear * - hx hxm near_bin den_lower mm65 envelope
      let j := ⌊x⌋₊
      have j1 : 1 ≤ j := Nat.le_floor (by simpa using hx)
      have xj : (j:ℝ) ≤ x := Nat.floor_le (by linarith)
      have jx : x < (j:ℝ)+1 := Nat.lt_floor_add_one x
      by_cases hj : j < 5
      · let i := ⌊16*(x-j)⌋₊
        have i16 : i < 16 := (Nat.floor_lt (by linarith : 0 ≤ 16*(x-j))).mpr (by push_cast; linarith)
        let z : Fin 4 := ⟨j-1,by omega⟩
        let b : Fin 16 := ⟨i,i16⟩
        have castz : (z.val:ℝ)+1 = j := by exact_mod_cast (show z.val+1=j by dsimp [z]; omega)
        have l : (b.val:ℝ)/16 ≤ x-(z.val+1) := by
          rw [castz]; linarith only [show (i:ℝ) ≤ 16*(x-j) from Nat.floor_le (by linarith)]
        have u : x-(z.val+1) ≤ (b.succ.val:ℝ)/16 := by
          rw [castz]; change x-j ≤ ((i+1:ℕ):ℝ)/16; push_cast
          linarith only [show 16*(x-j) < (i:ℝ)+1 from Nat.lt_floor_add_one _]
        have h := near_bin z b x l u hxm
        change _ ≤ cap 0 j ∧ _ ≤ cap 1 j ∧ _ ≤ cap 2 j
        simpa [cap,show j ≠ 0 by omega,hj,z] using h
      · have j5 : (5:ℝ) ≤ j := by exact_mod_cast (show 5 ≤ j by omega)
        have jpos : (0:ℝ) < j := by linarith
        have de := (den_lower m x 1 mm65 (by norm_num) (by norm_num) hx hxm).2
        rw [show Real.pi*x/m = Real.pi/m*x by ring] at de
        have low : 2*(j:ℝ) ≤ F x := by change _ ≤ m*_; linarith
        obtain ⟨h0,h1,h2⟩ := envelope (by norm_num : (0:ℝ)<5) (by linarith) hxm
          (show 0 < 2*(j:ℝ) by positivity) low (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
          (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
        change _ ≤ cap 0 j ∧ _ ≤ cap 1 j ∧ _ ≤ cap 2 j
        simp only [cap,if_neg (show j ≠ 0 by omega),if_neg hj]
        norm_num [tail0,tail1,tail2,p,mul_pow] at h0 h1 h2 ⊢
        exact ⟨h0,h1,h2⟩
    have sum_cap (k N : ℕ) :
        ∑ j ∈ Finset.range N, cap k j ≤ (∑ j ∈ Finset.range 5, cap k j) +
          (if k=0 then tail0 else if k=1 then tail1 else tail2)/(16*3*4^3) := by
      clear * - cap_nonneg tail
      let a := if k=0 then tail0 else if k=1 then tail1 else tail2
      have ha : 0 ≤ a := by dsimp [a,tail0,tail1,tail2,p]; split_ifs <;> positivity
      have inc : Finset.range N ⊆ Finset.range (5+N) := Finset.range_mono (by omega)
      apply (Finset.sum_le_sum_of_subset_of_nonneg inc (fun j _ _ => cap_nonneg k j)).trans
      rw [Finset.sum_range_add]
      apply add_le_add_right
      have eq (j : ℕ) : cap k (5+j) = (a/16)*(1/(4+(j:ℝ)+1)^4) := by
        simp only [cap,if_neg (show 5+j ≠ 0 by omega),if_neg (show ¬5+j<5 by omega)]
        change a/(16*((5+j:ℕ):ℝ)^4) = _
        push_cast
        rw [show 4+(j:ℝ)+1 = 5+j by ring]
        simp [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
      simp_rw [eq, ← Finset.mul_sum]
      have t := tail 4 (by norm_num) N
      calc
        _ ≤ (a/16)*(1/(3*4^3)) := mul_le_mul_of_nonneg_left
          (t.trans (sub_le_self _ (by positivity))) (by positivity)
        _ = _ := by dsimp [a]; ring
    have rescale (x : ℝ) :
        deriv H x = m⁻¹*deriv (kernel fc) (m⁻¹*x) ∧
        deriv (deriv H) x = m⁻¹^2*deriv (deriv (kernel fc)) (m⁻¹*x) := by
      have d : deriv H = fun y => m⁻¹*deriv (kernel fc) (m⁻¹*y) :=
        funext (deriv_comp_mul_left m⁻¹ (kernel fc))
      refine ⟨congrFun d x, ?_⟩
      rw [d, deriv_const_mul_field, deriv_comp_mul_left]
      change m⁻¹*(m⁻¹*_) = _
      ring
    have site_sep {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) (hne : s ≠ t) :
        1/((fc:ℝ)/2+1) ≤ dist (s : UnitAddCircle) (t : UnitAddCircle) := by
      clear * - hT hsep hs ht hne
      have mem {u : ℝ} (hu : u ∈ T) : u ∈ Set.Ico (0:ℝ) (0+1) := by simpa using hT u hu
      have e : (s : UnitAddCircle) ≠ (t : UnitAddCircle) := fun h =>
        hne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (mem hs) (mem ht)).mp h)
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp (hsep.trans
        (iInf_le_of_le (s : UnitAddCircle) (iInf_le_of_le (Finset.mem_image_of_mem _ hs)
        (iInf_le_of_le (t : UnitAddCircle) (iInf_le_of_le (Finset.mem_image_of_mem _ ht) (iInf_le _ e))))))
    have lifted_sep {s t a b : ℝ} (hs : s ∈ T) (ht : t ∈ T) (hne : s ≠ t)
        (hab : ((a-b : ℝ) : UnitAddCircle) = ((s-t : ℝ) : UnitAddCircle)) :
        1 ≤ |((fc : ℝ)/2+1)*a - ((fc : ℝ)/2+1)*b| := by
      clear * - site_sep hfc hs ht hne hab
      have sep := site_sep hs ht hne
      rw [dist_eq_norm, ← AddCircle.coe_sub, ← hab] at sep
      have db : 1/((fc:ℝ)/2+1) ≤ |a-b| := sep.trans QuotientAddGroup.norm_mk_le_norm
      have pos : 0 < (fc : ℝ) := by exact_mod_cast (show 0 < fc by omega)
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (fc : ℝ)/2+1)]
      exact (by simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < (fc:ℝ)/2+1)).mp db)
    have pack_side (U : Finset ℝ) (x f : ℝ → ℝ) (cap : ℕ → ℝ) (N : ℕ)
        (hx : ∀ t ∈ U, 0 ≤ x t) (hr : ∀ t ∈ U, ⌊x t⌋₊ < N)
        (hs : ∀ s ∈ U, ∀ t ∈ U, s ≠ t → 1 ≤ |x s-x t|)
        (hb : ∀ t ∈ U, f t ≤ cap ⌊x t⌋₊) (hc : ∀ j, 0 ≤ cap j) :
        ∑ t ∈ U, f t ≤ ∑ j ∈ Finset.range N, cap j := by
      clear * - hx hr hs hb hc
      let bin := fun t => ⌊x t⌋₊
      have inj : Set.InjOn bin U := by
        intro s hS t hT eq
        by_contra ne
        have h := hs s hS t hT ne
        change ⌊x s⌋₊ = ⌊x t⌋₊ at eq
        have a := Nat.floor_le (hx s hS)
        have b := Nat.lt_floor_add_one (x s)
        rw [eq] at a b
        have lt : |x s-x t| < 1 := abs_lt.mpr ⟨by linarith only [a,Nat.lt_floor_add_one (x t)],
          by linarith only [b,Nat.floor_le (hx t hT)]⟩
        exact h.not_gt lt
      calc
        _ ≤ ∑ t ∈ U, cap (bin t) := Finset.sum_le_sum hb
        _ = ∑ j ∈ U.image bin, cap j := (Finset.sum_image inj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
          intro j hj
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_range.mpr (hr t ht)) (fun j _ _ => hc j)
    let lift (t s : ℝ) : ℝ := (AddCircle.equivIco 1 (-(1/2 : ℝ)) ((s-t : ℝ) : UnitAddCircle)).val
    have lift_eq (t s : ℝ) : ((lift t s : ℝ) : UnitAddCircle) = ((s-t : ℝ) : UnitAddCircle) :=
      AddCircle.coe_equivIco
    have kernel_period : Function.Periodic (kernel fc) 1 := by
      have coef : (fc : ℝ) / 2 + 1 = ((n+1 : ℕ) : ℝ) := by rw [hn]; push_cast; ring
      intro x
      simp only [kernel, coef, mul_add, mul_one, Real.sin_add_pi, neg_eq_zero]
      split_ifs
      · rfl
      · rw [Real.sin_add_nat_mul_pi]
        have sign : ((-1 : ℝ) ^ (n + 1)) ^ 4 = 1 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]
          norm_num
        rw [div_pow, mul_pow, sign, one_mul, div_pow, mul_neg]
        ring
    have deriv_period : Function.Periodic (deriv (kernel fc)) 1 := by
      intro x
      rw [← deriv_comp_add_const]
      exact congrArg (fun f : ℝ → ℝ => deriv f x) (funext kernel_period)
    have second_period : Function.Periodic (deriv (deriv (kernel fc))) 1 := by
      intro x
      rw [← deriv_comp_add_const]
      exact congrArg (fun f : ℝ → ℝ => deriv f x) (funext deriv_period)
    have absolute_lift (f : ℝ → ℝ) (period : Function.Periodic f 1)
        (symm : ∀ x, |f (-x)| = |f x|) (t s : ℝ) : |f (t-s)| = |f (abs (lift t s))| := by
      have he : f (lift t s) = f (s-t) := congrArg period.lift (lift_eq t s)
      rw [← neg_sub s t, symm, ← he]
      rcases le_total 0 (lift t s) with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, symm]
    have oddD (x : ℝ) : deriv (kernel fc) (-x) = -deriv (kernel fc) x := by
      have h := deriv_comp_neg (kernel fc) x
      rw [ke] at h
      linarith
    have evenDD (x : ℝ) : deriv (deriv (kernel fc)) (-x) = deriv (deriv (kernel fc)) x := by
      have h := deriv_comp_neg (deriv (kernel fc)) x
      rw [funext oddD] at h
      simpa using (neg_inj.mp (by simpa only [deriv.fun_neg] using h)).symm
    have lift_bound (t s : ℝ) : |lift t s| ≤ 1/2 := by
      have h := (AddCircle.equivIco 1 (-(1/2 : ℝ)) ((s-t : ℝ) : UnitAddCircle)).property
      exact abs_le.mpr ⟨h.1, by linarith only [show lift t s < -(1/2 : ℝ)+1 from h.2]⟩
    have lsep (t s u : ℝ) (hs : s ∈ T) (hu : u ∈ T) (hne : s ≠ u) :
        1 ≤ |m*lift t s - m*lift t u| := by
      apply lifted_sep hs hu hne
      simp only [AddCircle.coe_sub, lift_eq]
      abel
    have row_pack (t : ℝ) (f : ℝ → ℝ) (cap : ℕ → ℝ)
        (hb : ∀ s ∈ T.erase t, f s ≤ cap ⌊|m*lift t s|⌋₊)
        (hc : ∀ j, 0 ≤ cap j) :
        ∑ s ∈ T.erase t, f s ≤ 2 * ∑ j ∈ Finset.range (⌊m/2⌋₊+1), cap j := by
      clear * - lift_bound lsep pack_side hb hc
      let U := T.erase t
      let P := fun s => 0 ≤ m*lift t s
      have side (Q : ℝ → Prop) [DecidablePred Q]
          (sg : ∀ s ∈ U.filter Q, ∀ u ∈ U.filter Q,
            abs (abs (m*lift t s) - abs (m*lift t u)) = |m*lift t s - m*lift t u|) :
          ∑ s ∈ U.filter Q, f s ≤ ∑ j ∈ Finset.range (⌊m/2⌋₊+1), cap j := by
        have sub {s} (hs : s ∈ U.filter Q) : s ∈ T.erase t := (Finset.mem_filter.mp hs).1
        refine pack_side _ (fun s => |m*lift t s|) _ _ _ (fun _ _ => abs_nonneg _) ?_
          (fun s hs u hu ne => (sg s hs u hu).symm ▸
            lsep t s u (Finset.mem_of_mem_erase (sub hs)) (Finset.mem_of_mem_erase (sub hu)) ne)
          (fun s hs => hb s (sub hs)) hc
        intro s _
        apply Nat.lt_succ_of_le
        apply Nat.floor_le_floor
        have hm : 0 ≤ m := by dsimp [m]; positivity
        rw [abs_mul, abs_of_nonneg hm]
        linarith only [mul_le_mul_of_nonneg_left (lift_bound t s) hm]
      have hp := side P (fun s hs u hu => by
        rw [abs_of_nonneg (show 0 ≤ m*lift t s from (Finset.mem_filter.mp hs).2),
          abs_of_nonneg (show 0 ≤ m*lift t u from (Finset.mem_filter.mp hu).2)])
      have hn := side (fun s => ¬ P s) (fun s hs u hu => by
        rw [abs_of_neg (lt_of_not_ge (show ¬ 0 ≤ m*lift t s from (Finset.mem_filter.mp hs).2)),
          abs_of_neg (lt_of_not_ge (show ¬ 0 ≤ m*lift t u from (Finset.mem_filter.mp hu).2)),
          neg_sub_neg, abs_sub_comm])
      rw [← Finset.sum_filter_add_sum_filter_not U P]
      linarith only [hp,hn]
    have row_est (t : ℝ) (ht : t ∈ T) (k : ℕ) :
        ∑ s ∈ T.erase t, |jet k (t-s)| ≤
          (if k=0 then 0.0073 else if k=1 then 0.077 else 0.92) := by
      clear * - lifted_sep lift_eq lift_bound ke oddD evenDD kernel_period deriv_period second_period absolute_lift bin_all rescale row_pack sum_cap cap_nonneg mm ht
      have hb (s : ℝ) (hs : s ∈ T.erase t) :
          |jet k (t-s)| ≤ cap k ⌊|m*lift t s|⌋₊ := by
        let x := |m*lift t s|
        have x1 : 1 ≤ x := by
          have h := lifted_sep (Finset.mem_of_mem_erase hs) ht (Finset.ne_of_mem_erase hs)
            (a := lift t s) (b := 0) (by simpa using lift_eq t s)
          simpa [x] using h
        have hh : x ≤ m/2 := by
          dsimp [x]; rw [abs_mul, abs_of_pos mm]
          linarith only [mul_le_mul_of_nonneg_left (lift_bound t s) mm.le]
        have xx : m⁻¹*x = |lift t s| := by
          dsimp [x]; rw [abs_mul, abs_of_pos mm, inv_mul_cancel_left₀ mm.ne']
        obtain ⟨h0,h1,h2⟩ := bin_all x1 hh
        obtain ⟨d1,d2⟩ := rescale x
        rw [show H x = kernel fc (m⁻¹*x) from rfl,xx] at h0
        rw [d1,xx,abs_mul] at h1
        rw [d2,xx,abs_mul] at h2
        by_cases k0 : k=0
        · simpa only [jet,k0,if_true,absolute_lift _ kernel_period
            (fun x => congrArg abs (congrFun ke x)) t s] using
            (show |kernel fc (t-s)| ≤ cap 0 ⌊x⌋₊ from
              (absolute_lift _ kernel_period (fun x => congrArg abs (congrFun ke x)) t s).trans_le h0)
        by_cases k1 : k=1
        · subst k
          simpa only [jet,x,if_false,if_true,one_ne_zero,abs_mul,
            absolute_lift _ deriv_period (fun y => by rw [oddD,abs_neg]) t s] using h1
        · simpa only [jet,x,if_neg k0,if_neg k1,abs_mul,cap,
            if_neg (by decide : ¬2=0),if_neg (by decide : ¬2=1),
            absolute_lift _ second_period (fun y => by rw [evenDD]) t s] using h2
      apply (row_pack t _ _ hb (cap_nonneg k)).trans
      apply (mul_le_mul_of_nonneg_left (sum_cap k _) (by norm_num : (0:ℝ) ≤ 2)).trans
      simp only [Finset.sum_range_succ,Finset.sum_range_zero]
      by_cases e : k=0
      · subst k
        change 2*(0+0+2806/1000000+316/1000000+78/1000000+28/1000000+1/(16*3*4^3):ℝ) ≤ 0.0073
        norm_num1
      by_cases e' : k=1
      · subst k
        change 2*(0+0+29537/1000000+2566/1000000+576/1000000+194/1000000+
          (4*(22/7)+4/5)/(16*3*4^3):ℝ) ≤ 0.077
        norm_num1
      · simp only [cap,if_neg e,if_neg e']
        change 2*(0+0+379545/1000000+26367/1000000+5344/1000000+1709/1000000+
          (12*(22/7)^2+32*(22/7)/5+20/25+4*(22/7)^2/65^2)/(16*3*4^3):ℝ) ≤ 0.92
        norm_num1
    exact fun k t ht => row_est t ht k
  decide +kernel

end SuperResolution

end
open MeasureTheory SuperResolution
namespace AetherNearSpike
theorem cosineForm (fc n : ℕ) (hn : fc = n+n) :
    ∀ t : ℝ, |t| < 1 → kernel fc t =
      ((∑ j ∈ Finset.range (n+1), Real.cos (((2*(j:ℝ)-(n:ℝ))*Real.pi)*t)) /
        ((n:ℝ)+1))^4 := by
  clear * - hn
  intro t ht
  let z := Real.pi*t
  have hm : (fc:ℝ)/2 + 1 = (n:ℝ)+1 := by rw [hn]; push_cast; ring
  have mm : (n:ℝ)+1 ≠ 0 := by positivity
  let S := ∑ j ∈ Finset.range (n+1), Real.cos (((2*(j:ℝ)-(n:ℝ))*Real.pi)*t)
  have sum_id : Real.sin z * S = Real.sin (((n:ℝ)+1)*z) := by
    have h := Real.sin_mul_sum_cos (n+1) (2*z) (-(n:ℝ)*z)
    push_cast at h
    rw [show 2*z/2 = z by ring,
      show ((n:ℝ)+1-1)*(2*z)/2 + -(n:ℝ)*z = 0 by ring,Real.cos_zero,mul_one,
      show ((n:ℝ)+1)*(2*z)/2 = ((n:ℝ)+1)*z by ring] at h
    rw [← h]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    dsimp [z]
    ring
  simp only [kernel,hm]
  change (if Real.sin z = 0 then 1 else (Real.sin ((((n:ℝ)+1)*Real.pi)*t) /
    (((n:ℝ)+1)*Real.sin z))^4) = (S/((n:ℝ)+1))^4
  split_ifs with hs
  · have zsmall : |z| < Real.pi := by
      dsimp [z]
      rw [abs_mul,abs_of_pos Real.pi_pos]
      simpa using mul_lt_mul_of_pos_left ht Real.pi_pos
    have zzero := (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp zsmall).1 (abs_lt.mp zsmall).2).mp hs
    have tz : t = 0 := (mul_eq_zero.mp zzero).resolve_left Real.pi_ne_zero
    simp [S,tz,mm]
  · rw [show ((n:ℝ)+1)*Real.pi*t = ((n:ℝ)+1)*z by dsimp [z]; ring, ← sum_id]
    congr 1
    field_simp
theorem periodicKernel (fc : ℕ) (hev : Even fc) : Function.Periodic (kernel fc) 1 := by
  obtain ⟨n, hn⟩ := hev
  have coef : (fc : ℝ) / 2 + 1 = ((n+1 : ℕ) : ℝ) := by rw [hn]; push_cast; ring
  intro x
  simp only [kernel, coef, mul_add, mul_one, Real.sin_add_pi, neg_eq_zero]
  split_ifs
  · rfl
  · rw [Real.sin_add_nat_mul_pi]
    have sign : ((-1 : ℝ) ^ (n + 1)) ^ 4 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [div_pow, mul_pow, sign, one_mul, div_pow, mul_neg]
    ring
theorem kernelJets (fc : ℕ) (m : ℝ) (mid : m = (fc:ℝ)/2+1) (mm65 : 65 ≤ m)
    (Y : ℝ) (Ylo : 0.916 ≤ Y) (Yup : Y ≤ m/2)
    (fylo : 2.83 ≤ m*Real.sin (Real.pi/m*Y)) :
    let R := fun a : ℝ => kernel fc (m⁻¹*a)
    let den := fun y : ℝ => m*Real.sin (Real.pi/m*y)
    |deriv (deriv R) Y| ≤ 110*(1/(den Y)^4) ∧
    |deriv (deriv (deriv R)) Y| ≤ 1600*(1/(den Y)^4) := by
  clear * - mid mm65 Ylo Yup fylo
  intro R den
  have fm : 0 < m := by linarith only [mm65]
  have Ypos : 0 < Y := by linarith only [Ylo]
  let p := Real.pi
  let c0 := p/m
  let den1 := fun y : ℝ => p*Real.cos (c0*y)
  change 2.83 ≤ den Y at fylo
  have fy : 0 < den Y := by linarith only [fylo]
  let S := fun a y : ℝ => Real.sin (a*y)
  let C := fun a y : ℝ => Real.cos (a*y)
  have lin (a y : ℝ) : HasDerivAt (fun z => a*z) a y := by simpa using (hasDerivAt_id y).const_mul a
  have ds (a y : ℝ) : HasDerivAt (S a) (C a y*a) y := (lin a y).sin
  have dc (a y : ℝ) : HasDerivAt (C a) (-S a y*a) y := (lin a y).cos
  let a := 2*p
  let b := 4*p
  let U := fun y => 3/8 + (-1/2)*C a y + (1/8)*C b y
  let U1 := fun y => (a/2)*S a y + (-b/8)*S b y
  let U2 := fun y => (a^2/2)*C a y + (-b^2/8)*C b y
  let U3 := fun y => (-a^3/2)*S a y + (b^3/8)*S b y
  have du (y : ℝ) : HasDerivAt U (U1 y) y := by
    apply (((((dc a y).const_mul (-1/2)).const_add (3/8))).add ((dc b y).const_mul (1/8))).congr_deriv
    dsimp only [U1,Pi.pow_apply]; ring
  have du1 (y : ℝ) : HasDerivAt U1 (U2 y) y := by
    apply (((ds a y).const_mul (a/2)).add ((ds b y).const_mul (-b/8))).congr_deriv
    dsimp only [U2,Pi.pow_apply]; ring
  have du2 (y : ℝ) : HasDerivAt U2 (U3 y) y := by
    apply (((dc a y).const_mul (a^2/2)).add ((dc b y).const_mul (-b^2/8))).congr_deriv
    dsimp only [U3,Pi.pow_apply]; ring
  have Ueq (y : ℝ) : U y = Real.sin (p*y)^4 := by
    clear * - y
    dsimp only [U,C,a,b]
    rw [show 4*p*y = 2*(2*p*y) by ring,Real.cos_two_mul,
      show 2*p*y = 2*(p*y) by ring,Real.cos_two_mul]
    linarith only [Real.sin_sq_add_cos_sq (p*y),
      congrArg (fun r : ℝ => r^2) (show Real.sin (p*y)^2 = 1-Real.cos (p*y)^2 by linarith only [Real.sin_sq_add_cos_sq (p*y)])]
  have abS (c : ℝ) : |S c Y| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  have abC (c : ℝ) : |C c Y| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have pp : 0 < p := Real.pi_pos
  have pmax : p ≤ 3.142 := by dsimp [p]; linarith only [Real.pi_lt_d4]
  have ub : |U Y| ≤ 1 := by
    rw [Ueq,abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abS p) 4
  have twoTerms (c d u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
      |c*u+d*v| ≤ |c|+|d| := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hu) (mul_le_of_le_one_right (abs_nonneg _) hv)
  have ap : 0 ≤ a := by dsimp only [a]; positivity
  have bp' : 0 ≤ b := by dsimp only [b]; positivity
  have ub1 : |U1 Y| ≤ 4.72 := by
    apply (twoTerms _ _ _ _ (abS a) (abS b)).trans
    simp only [abs_div,abs_neg,abs_of_nonneg ap,abs_of_nonneg bp',Nat.abs_ofNat]
    dsimp only [a,b]; linarith only [pmax]
  have ub2 : |U2 Y| ≤ 40 := by
    apply (twoTerms _ _ _ _ (abC a) (abC b)).trans
    simp only [abs_div,abs_neg,abs_pow,abs_of_nonneg ap,abs_of_nonneg bp',Nat.abs_ofNat]
    dsimp only [a,b]; linarith only [pow_le_pow_left₀ pp.le pmax 2]
  have ub3 : |U3 Y| ≤ 375 := by
    apply (twoTerms _ _ _ _ (abS a) (abS b)).trans
    simp only [abs_div,abs_neg,abs_pow,abs_of_nonneg ap,abs_of_nonneg bp',Nat.abs_ofNat]
    dsimp only [a,b]; linarith only [pow_le_pow_left₀ pp.le pmax 3]
  have fd (y : ℝ) : HasDerivAt den (den1 y) y := by
    apply ((ds c0 y).const_mul m).congr_deriv
    show m*(C c0 y*c0) = p*C c0 y
    dsimp only [c0]; field_simp <;> ring
  have gd (y : ℝ) : HasDerivAt den1 (-c0^2*den y) y := by
    apply ((dc c0 y).const_mul p).congr_deriv
    change p*(-S c0 y*c0) = -c0^2*(m*S c0 y)
    dsimp only [c0]; field_simp <;> ring
  let B := fun y => (den y)⁻¹
  let V := fun y => B y^4
  let V1 := fun y => -4*den1 y*B y^5
  let V2 := fun y => 20*(den1 y)^2*B y^6 + 4*c0^2*B y^4
  let V3 := fun y => -120*(den1 y)^3*B y^7 - 56*c0^2*den1 y*B y^5
  have db (y : ℝ) (h : den y ≠ 0) : HasDerivAt B (-den1 y*B y^2) y := by
    apply ((fd y).inv h).congr_deriv
    simp [B,div_eq_mul_inv]
  have cancel (y : ℝ) (h : den y ≠ 0) (i : ℕ) : den y*B y^(i+1) = B y^i := by
    rw [pow_succ', ← mul_assoc,show den y*B y = 1 from mul_inv_cancel₀ h,one_mul]
  have dv (y : ℝ) (h : den y ≠ 0) : HasDerivAt V (V1 y) y := by
    clear * - db h
    clear_value B den1
    apply ((db y h).pow 4).congr_deriv
    dsimp only [V1]; ring
  have dv1 (y : ℝ) (h : den y ≠ 0) : HasDerivAt V1 (V2 y) y := by
    clear * - gd db cancel h
    clear_value B den1
    apply (((gd y).const_mul (-4)).mul ((db y h).pow 5)).congr_deriv
    simp only [V2,Pi.pow_apply]
    linear_combination 4*c0^2*cancel y h 4
  have dv2 (y : ℝ) (h : den y ≠ 0) : HasDerivAt V2 (V3 y) y := by
    clear * - gd db cancel h
    clear_value B den1
    apply (((((gd y).pow 2).const_mul 20).mul ((db y h).pow 6)).add
      (((db y h).pow 4).const_mul (4*c0^2))).congr_deriv
    simp only [V3,Pi.pow_apply]
    linear_combination -40*c0^2*den1 y*cancel y h 5
  have prod : Filter.EventuallyEq (nhds Y) R (fun y => U y*V y) := by
    clear * - fd fy mid Ueq fm
    filter_upwards [(fd Y).continuousAt.eventually_ne fy.ne'] with y h
    have ns : Real.sin (Real.pi*(m⁻¹*y)) ≠ 0 := by
      intro he
      apply h
      simp [den,c0,p,show Real.pi/m*y = Real.pi*(m⁻¹*y) by ring,he]
    dsimp only [R,kernel]
    rw [if_neg ns,← mid,Ueq]
    dsimp only [den,c0,p,V,B]
    rw [show m*Real.pi*(m⁻¹*y) = Real.pi*y by field_simp,
      show Real.pi*(m⁻¹*y) = Real.pi/m*y by ring,div_pow,div_eq_mul_inv,inv_pow]

  let W1 := fun y => U1 y*V y + U y*V1 y
  let W2 := fun y => U2 y*V y + 2*U1 y*V1 y + U y*V2 y
  let W3 := U3 Y*V Y + 3*U2 Y*V1 Y + 3*U1 Y*V2 Y + U Y*V3 Y
  have w1 : Filter.EventuallyEq (nhds Y) (deriv R) W1 := by
    apply prod.deriv.trans
    filter_upwards [(fd Y).continuousAt.eventually_ne fy.ne'] with y h
    exact ((du y).fun_mul (dv y h)).deriv
  have w2 : Filter.EventuallyEq (nhds Y) (deriv (deriv R)) W2 := by
    apply w1.deriv.trans
    filter_upwards [(fd Y).continuousAt.eventually_ne fy.ne'] with y h
    apply ((((du1 y).mul (dv y h)).add ((du y).mul (dv1 y h))).deriv).trans
    dsimp only [W2,Pi.pow_apply]; ring
  have w3 : deriv (deriv (deriv R)) Y = W3 := by
    apply w2.deriv_eq.trans
    apply (((((du2 Y).mul (dv Y fy.ne')).add (((du1 Y).const_mul 2).mul (dv1 Y fy.ne'))).add
      ((du Y).mul (dv2 Y fy.ne'))).deriv).trans
    dsimp only [W3,Pi.pow_apply]; ring
  let b0 := B Y^4
  let l := den1 Y*B Y
  have Hc : c0*Y ≤ Real.pi/2 := by
    change Real.pi/m*Y ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ fm]
    linarith only [mul_le_mul_of_nonneg_left Yup Real.pi_pos.le]
  have cg : 0 ≤ c0*Y := mul_nonneg (div_nonneg pp.le fm.le) Ypos.le
  have hg : 0 ≤ den1 Y := mul_nonneg pp.le (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [cg,Real.pi_pos],Hc⟩)
  have lp : 0 ≤ l := mul_nonneg hg (inv_nonneg.mpr fy.le)
  have lmax : l ≤ 1.12 := by
    change den1 Y*(den Y)⁻¹ ≤ _
    rw [← div_eq_mul_inv,div_le_iff₀ fy]
    dsimp only [den1]
    linarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one (c0*Y)) pp.le,pmax,fylo]
  have cp : 0 ≤ c0 := div_nonneg pp.le fm.le
  have cm : c0 ≤ 0.05 := (div_le_iff₀ fm).mpr (by linarith only [mm65,pmax])
  have bp : 0 ≤ b0 := by dsimp [b0]; positivity
  have v0 : |V Y| = b0 := abs_of_nonneg bp
  have v1 : |V1 Y| ≤ 4.48*b0 := by
    clear * - bp lp fy lmax
    have e : V1 Y = -(4*l*b0) := by dsimp only [V1,l,b0]; ring
    rw [e,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 4*l*b0)]
    exact mul_le_mul_of_nonneg_right (by linarith only [lmax]) bp
  have v2 : |V2 Y| ≤ 25.1*b0 := by
    clear * - bp lp fy lmax cp cm
    have e : V2 Y = (20*l^2+4*c0^2)*b0 := by dsimp only [V2,l,b0]; ring
    rw [e,abs_of_nonneg (by positivity : 0 ≤ (20*l^2+4*c0^2)*b0)]
    apply mul_le_mul_of_nonneg_right _ bp
    linarith only [pow_le_pow_left₀ lp lmax 2,pow_le_pow_left₀ cp cm 2]
  have v3 : |V3 Y| ≤ 170*b0 := by
    clear * - bp lp fy lmax cp cm
    have e : V3 Y = -((120*l^3+56*c0^2*l)*b0) := by dsimp only [V3,l,b0]; ring
    rw [e,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (120*l^3+56*c0^2*l)*b0)]
    apply mul_le_mul_of_nonneg_right _ bp
    calc
      _ ≤ 120*1.12^3+56*0.05^2*(1.12:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have eqb : 1/den Y^4 = b0 := by simp [b0,B]
  rw [eqb]
  clear * - w2 w3 ub ub1 ub2 ub3 bp v0 v1 v2 v3
  clear_value U U1 U2 U3 V V1 V2 V3
  have tri (a b c : ℝ) : |a+b+c| ≤ |a| + |b| + |c| :=
    (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
  constructor
  · rw [w2.eq_of_nhds]
    apply (tri ..).trans
    simp only [abs_mul,Nat.abs_ofNat,v0]
    calc
      _ ≤ 40*b0+2*4.72*(4.48*b0)+1*(25.1*b0) := by gcongr
      _ ≤ _ := by change _ ≤ 110*b0; linarith only [bp]
  · rw [w3]
    apply (abs_add_le ..).trans
    apply (add_le_add (tri ..) le_rfl).trans
    simp only [abs_mul,Nat.abs_ofNat,v0]
    calc
      _ ≤ 375*b0+3*40*(4.48*b0)+3*4.72*(25.1*b0)+1*(170*b0) := by gcongr
      _ ≤ _ := by change _ ≤ 1600*b0; linarith only [bp]
theorem remoteBounds (fc : ℕ) (hfc : 128 ≤ fc) (hev : Even fc) (ks : ContDiff ℝ (3:ℕ) (kernel fc))
    (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1)
    (hsep : ENNReal.ofReal (1 / ((fc:ℝ)/2+1)) ≤ minSep (circlePts T))
    (τ : ℝ) (hτ : τ ∈ T) (x : ℝ) (hz : |x-τ| < 0.1649/(fc:ℝ)) :
    let J := fun s => deriv (deriv (kernel fc)) (x-s)
    let L := fun s => deriv (deriv (deriv (kernel fc))) (x-s)
    ∑ s ∈ T.erase τ, |J s| ≤ 1.1*(fc:ℝ)^2 ∧ ∑ s ∈ T.erase τ, |L s| ≤ 8*(fc:ℝ)^3 := by
  clear * - ks hfc hev hT hsep hτ hz
  classical
  let f : ℝ := fc
  have hf : (0:ℝ) < fc := by exact_mod_cast (show 0 < fc by omega)
  obtain ⟨n,hn⟩ := hev
  let m : ℝ := f/2+1
  have fm : 0 < m := by dsimp [m,f]; positivity
  have mid : m = (fc:ℝ)/2+1 := rfl
  have kernel_period := periodicKernel fc ⟨n,hn⟩
  intro J L
  let z := x-τ
  let y := f*z
  have hy : |y| ≤ 0.165 := by
    rw [show |y| = |z| *f by dsimp [y]; rw [abs_mul,abs_of_pos hf,mul_comm]]
    linarith only [(lt_div_iff₀ hf).mp hz]
  have site_sep {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) (hne : s ≠ t) :
      1/((fc:ℝ)/2+1) ≤ dist (s : UnitAddCircle) (t : UnitAddCircle) := by
    clear * - hT hsep hs ht hne
    have mem {u : ℝ} (hu : u ∈ T) : u ∈ Set.Ico (0:ℝ) (0+1) := by simpa using hT u hu
    have e : (s : UnitAddCircle) ≠ (t : UnitAddCircle) := fun h =>
      hne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (mem hs) (mem ht)).mp h)
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp (hsep.trans
      (iInf_le_of_le (s : UnitAddCircle) (iInf_le_of_le (Finset.mem_image_of_mem _ hs)
      (iInf_le_of_le (t : UnitAddCircle) (iInf_le_of_le (Finset.mem_image_of_mem _ ht) (iInf_le _ e))))))
  have lifted_sep {s t a b : ℝ} (hs : s ∈ T) (ht : t ∈ T) (hne : s ≠ t)
      (hab : ((a-b : ℝ) : UnitAddCircle) = ((s-t : ℝ) : UnitAddCircle)) :
      1 ≤ |((fc : ℝ)/2+1)*a - ((fc : ℝ)/2+1)*b| := by
    clear * - site_sep hfc hs ht hne hab
    have sep := site_sep hs ht hne
    rw [dist_eq_norm, ← AddCircle.coe_sub, ← hab] at sep
    have db : 1/((fc:ℝ)/2+1) ≤ |a-b| := sep.trans QuotientAddGroup.norm_mk_le_norm
    have pos : 0 < (fc : ℝ) := by exact_mod_cast (show 0 < fc by omega)
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (fc : ℝ)/2+1)]
    exact (by simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < (fc:ℝ)/2+1)).mp db)
  let lift := fun t s : ℝ => (s-t) - (round (s-t) : ℤ)
  have lift_eq (t s : ℝ) : ((lift t s : ℝ) : UnitAddCircle) = ((s-t : ℝ) : UnitAddCircle) := by
    simp [lift,AddCircle.coe_sub]
  have lift_dist' (t s : ℝ) : |lift t s| = dist (s : UnitAddCircle) (t : UnitAddCircle) := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub,UnitAddCircle.norm_eq]
  have lift_bound (t s : ℝ) : |lift t s| ≤ 1/2 := abs_sub_round _
  have lsep (t s u : ℝ) (hs : s ∈ T) (hu : u ∈ T) (hne : s ≠ u) :
      1 ≤ |m*lift t s - m*lift t u| := by
    rw [mid]
    apply lifted_sep hs hu hne
    simp only [AddCircle.coe_sub, lift_eq]
    abel
  have tail (z : ℝ) (hz : 0 < z) (N : ℕ) :
      (∑ j ∈ Finset.range N, 1/(z+j+1)^4) ≤ 1/(3*z^3)-1/(3*(z+N)^3) := by
    clear * - hz
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have pos : 0 < z + N := by positivity
      have step (y : ℝ) (hy : 0 < y) :
          1/(y+1)^4 ≤ 1/(3*y^3) - 1/(3*(y+1)^3) := by
        field_simp
        linarith only [hy,sq_nonneg y,pow_pos hy 3]
      rw [← add_assoc]; linarith only [ih,step (z+N) pos]
  let cap (j : ℕ) : ℝ := if j=0 then 0 else if j<5 then 1/(2.83*j)^4 else 1/(1.83*j)^4
  have cn (j : ℕ) : 0 ≤ cap j := by dsimp [cap]; split_ifs <;> positivity
  have budget (M : ℕ) : ∑ j ∈ Finset.range M, cap j ≤ 0.018 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show M ≤ 5+M by omega)) (fun j _ _ => cn j)).trans
    rw [Finset.sum_range_add]
    clear * - tail cn
    have eq (j : ℕ) : cap (5+j) = (1/1.83^4)*(1/(4+(j:ℝ)+1)^4) := by
      simp only [cap,if_neg (show 5+j ≠ 0 by omega),if_neg (show ¬5+j<5 by omega)]
      push_cast
      rw [show 4+(j:ℝ)+1 = 5+j by ring,mul_pow]
      simp [div_eq_mul_inv,mul_inv_rev,mul_comm]
    simp_rw [eq,← Finset.mul_sum]
    have small : (∑ j ∈ Finset.range 5, cap j) ≤ 0.017 := by norm_num [Finset.sum_range_succ,cap]
    have htail := (tail 4 (by norm_num) M).trans (sub_le_self _ (by positivity))
    linarith only [small,htail]
  let index := fun s => ⌊|m*lift τ s|⌋₊
  have pack : ∑ s ∈ T.erase τ, cap (index s) ≤ 0.036 := by
    clear * - cn budget lsep
    let U := T.erase τ
    let coord := fun s => m*lift τ s
    let tag := fun s => (decide (0 ≤ coord s),index s)
    let N := U.sup index + 1
    have inj : Set.InjOn tag U := by
      intro s hs t ht e
      by_contra hne
      have gap := lsep τ s t (Finset.mem_of_mem_erase hs) (Finset.mem_of_mem_erase ht) hne
      change 1 ≤ |coord s-coord t| at gap
      have same : (0 ≤ coord s) ↔ (0 ≤ coord t) := by simpa only [tag,decide_eq_decide] using congrArg Prod.fst e
      have eq : ⌊|coord s|⌋ = ⌊|coord t|⌋ := by
        rw [← Int.natCast_floor_eq_floor (abs_nonneg _),← Int.natCast_floor_eq_floor (abs_nonneg _)]
        exact congrArg Nat.cast (congrArg Prod.snd e)
      have close := Int.abs_sub_lt_one_of_floor_eq_floor eq
      by_cases h : 0 ≤ coord s
      · rw [abs_of_nonneg h,abs_of_nonneg (same.mp h)] at close
        exact gap.not_gt close
      · rw [abs_of_neg (lt_of_not_ge h),abs_of_neg (lt_of_not_ge (fun h' => h (same.mpr h'))),neg_sub_neg,abs_sub_comm] at close
        exact gap.not_gt close
    calc
      _ = ∑ a ∈ U.image tag, cap a.2 := (Finset.sum_image inj).symm
      _ ≤ ∑ a ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range N, cap a.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => cn a.2)
        intro a ha
        obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := index) hs))⟩
      _ ≤ _ := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
        linarith only [budget N]
  have mlim : m ≤ 0.508*f := by
    rw [mid]; dsimp [f]; linarith only [show (128:ℝ) ≤ fc by exact_mod_cast hfc]
  suffices envs : ∀ s ∈ T.erase τ,
      |J s| ≤ (110*m^2)*cap (index s) ∧ |L s| ≤ (1600*m^3)*cap (index s) by
    have h2 := Finset.sum_le_sum (fun s hs => (envs s hs).1)
    have h3 := Finset.sum_le_sum (fun s hs => (envs s hs).2)
    rw [← Finset.mul_sum] at h2 h3
    constructor
    · apply h2.trans
      calc
        _ ≤ (110*(0.508*f)^2)*0.036 := by gcongr
        _ ≤ _ := by linarith only [sq_nonneg f]
    · apply h3.trans
      calc
        _ ≤ (1600*(0.508*f)^3)*0.036 := by gcongr
        _ ≤ _ := by linarith only [pow_pos hf 3]
  intro s hs
  let Y := m*|lift x s|
  let j := index s
  have jpos : 1 ≤ j := by
    apply Nat.le_floor
    have gap := lsep τ s τ (Finset.mem_of_mem_erase hs) hτ (Finset.ne_of_mem_erase hs)
    simpa [lift] using gap
  have jreal : (1:ℝ) ≤ j := by exact_mod_cast jpos
  have ylower : 0.916*j ≤ Y := by
    have tri := dist_triangle (s : UnitAddCircle) (x : UnitAddCircle) (τ : UnitAddCircle)
    have xx : dist (x : UnitAddCircle) (τ : UnitAddCircle) ≤ |z| := by
      rw [dist_eq_norm,← QuotientAddGroup.mk_sub]
      exact QuotientAddGroup.norm_mk_le_norm
    have cut : m*|z| ≤ 0.084 := by
      calc
        _ ≤ (0.508*f)*|z| := mul_le_mul_of_nonneg_right mlim (abs_nonneg _)
        _ ≤ _ := by linarith only [hy,show |y| = f*|z| by dsimp only [y]; rw [abs_mul,abs_of_pos (show 0 < f from hf)]]
    have fl := Nat.floor_le (abs_nonneg (m*lift τ s))
    change (j:ℝ) ≤ _ at fl
    rw [abs_mul,abs_of_pos fm,lift_dist'] at fl
    dsimp only [Y]
    rw [lift_dist']
    linarith only [fl,mul_le_mul_of_nonneg_left (tri.trans (add_le_add le_rfl xx)) fm.le,cut,jreal]
  have ke : (fun s : ℝ => kernel fc (-s)) = kernel fc := by
    funext s
    simp [kernel, mul_neg, Real.sin_neg]
  let R := fun a : ℝ => kernel fc (m⁻¹*a)
  have rescale (i : ℕ) (hi : i ≤ 3) :
      |iteratedDeriv i (kernel fc) (x-s)| = m^i*|iteratedDeriv i R Y| := by
    let g := iteratedDeriv i (kernel fc)
    have symm (y : ℝ) : |g (-y)| = |g y| := by
      have h := congrArg abs (iteratedDeriv_comp_neg i (kernel fc) y)
      rw [ke] at h
      simpa only [smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using h.symm
    have period : Function.Periodic g 1 := by
      intro y
      exact (congrFun (iteratedDeriv_comp_add_const i (kernel fc) 1) y).symm.trans
        (congrArg (fun f : ℝ → ℝ => iteratedDeriv i f y) (funext kernel_period))
    have eq : |g (x-s)| = |g (abs (lift x s))| := by
      rw [← neg_sub s x,symm,← show g (lift x s) = g (s-x) from congrArg period.lift (lift_eq x s)]
      rcases le_total 0 (lift x s) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,symm]
    have ksc : ContDiff ℝ i (kernel fc) := ks.of_le (by exact_mod_cast hi)
    have e := congrFun (iteratedDeriv_comp_const_mul ksc m⁻¹) Y
    change iteratedDeriv i R Y = m⁻¹^i * g (m⁻¹*(m*|lift x s|)) at e
    rw [inv_mul_cancel_left₀ fm.ne'] at e
    rw [e,abs_mul,abs_pow,abs_inv,abs_of_pos fm,← mul_assoc,inv_pow, mul_inv_cancel₀ (pow_ne_zero i fm.ne'),one_mul]
    exact eq
  have jt : |J s| = m^2*|deriv (deriv R) Y| := by
    simpa only [show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero,J,L] using rescale 2 (by decide)
  have lt' : |L s| = m^3*|deriv (deriv (deriv R)) Y| := by
    simpa only [show 3=2+1 by rfl,show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero,J,L] using rescale 3 le_rfl
  have Ypos : 0 < Y := by linarith only [ylower,jreal]
  have Yup : Y ≤ m/2 := by dsimp [Y]; linarith only [mul_le_mul_of_nonneg_left (lift_bound x s) fm.le]
  have mm65 : 65 ≤ m := by rw [mid]; linarith only [show (128:ℝ) ≤ fc by exact_mod_cast hfc]
  let p := Real.pi
  let c0 := p/m
  let den := fun y : ℝ => m*Real.sin (c0*y)
  let u := p*Y/m
  have du : den Y = m*Real.sin u := by dsimp only [den,c0,u]; rw [div_mul_eq_mul_div]
  have up : 0 < u := div_pos (mul_pos Real.pi_pos Ypos) fm
  have line : 2*Y ≤ den Y := by
    rw [du]
    have h := Real.mul_le_sin up.le (show u ≤ Real.pi/2 from (div_le_iff₀ fm).mpr
      (by linarith only [mul_le_mul_of_nonneg_left Yup Real.pi_pos.le]))
    calc
      _ = m*(2/p*u) := by dsimp only [u,p]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h fm.le
  have sharp : min (3.09*Y) 12 ≤ den Y := by
    by_cases h : Y ≤ 6
    · apply (min_le_left ..).trans
      have small : u ≤ 0.3 := (div_le_iff₀ fm).mpr (by
        linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_d4.le Ypos.le,h,mm65])
      have cube := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ up.le small 2) up.le
      have sinlow : 0.985*u ≤ Real.sin u := by linarith only [Real.sin_ge_sub_cube up.le,cube]
      have h := mul_le_mul_of_nonneg_left sinlow fm.le
      rw [du]
      have um : u*m = p*Y := div_mul_cancel₀ _ fm.ne'
      linarith only [h,um,Ypos,mul_le_mul_of_nonneg_right Real.pi_gt_d2.le Ypos.le]
    · exact (min_le_right ..).trans (by linarith only [h,line])
  have fy : 2.83 ≤ den Y := (le_min (by linarith only [ylower,jreal]) (by norm_num)).trans sharp
  have capDen : 1/(den Y)^4 ≤ cap j := by
    dsimp [cap]
    rw [if_neg (by omega : j ≠ 0)]
    split_ifs with hj
    · have hj4 : (j:ℝ) ≤ 4 := by exact_mod_cast (show j ≤ 4 by omega)
      have lb : 2.83*(j:ℝ) ≤ den Y :=
        (le_min (by linarith only [ylower,jreal]) (by linarith only [hj4])).trans sharp
      gcongr
    · have lb : 1.83*(j:ℝ) ≤ den Y := by linarith only [line,ylower,jreal]
      gcongr
  suffices jets : |deriv (deriv R) Y| ≤ 110*(1/(den Y)^4) ∧
      |deriv (deriv (deriv R)) Y| ≤ 1600*(1/(den Y)^4) by
    rw [jt,lt']
    constructor
    · calc
        _ ≤ m^2*(110*cap j) := by gcongr; exact jets.1.trans (by gcongr)
        _ = _ := by ring
    · calc
        _ ≤ m^3*(1600*cap j) := by gcongr; exact jets.2.trans (by gcongr)
        _ = _ := by ring
  exact kernelJets fc m mid mm65 Y (by linarith only [ylower,jreal]) Yup fy
theorem centerBounds (fc : ℕ) (hfc : 128 ≤ fc) (n : ℕ) (hn : fc = n+n)
    (z : ℝ) (hz : |z| < 0.1649/(fc:ℝ)) :
    |deriv (deriv (kernel fc)) z + 3*(fc:ℝ)^2| ≤ 0.6*(fc:ℝ)^2 ∧
    |deriv (deriv (kernel fc)) z| ≤ 4*(fc:ℝ)^2 ∧
    |deriv (deriv (deriv (kernel fc))) z| ≤ 22*(fc:ℝ)^3 := by
  clear * - hfc hn hz
  classical
  let f : ℝ := fc
  have hf : (0:ℝ) < fc := by exact_mod_cast (show 0 < fc by omega)
  let N := n+1
  let m : ℝ := N
  let ω := fun j : ℕ => (2*(j:ℝ)-(n:ℝ))*Real.pi/f
  let avg := fun g : ℕ → ℝ => (∑ j ∈ Finset.range N, g j)/m
  have fm : 0 < m := by dsimp [m,N]; positivity
  have avgle {g h : ℕ → ℝ} (p : ∀ j ∈ Finset.range N, g j ≤ h j) : avg g ≤ avg h :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum p) fm.le
  have avgc (a : ℝ) : avg (fun _ => a) = a := by simp [avg,m,fm.ne',div_eq_iff fm.ne']
  have avgscale (a : ℝ) (g : ℕ → ℝ) :
      avg (fun j => a*g j) = a*avg g := by dsimp [avg]; rw [← Finset.mul_sum]; ring
  have avabs (g : ℕ → ℝ) : |avg g| ≤ avg (fun j => |g j|) := by
    dsimp [avg]
    rw [abs_div,abs_of_pos fm]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) fm.le
  have ωbound (j : ℕ) (hj : j ∈ Finset.range N) : |ω j| ≤ 1.572 := by
    have hl : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by simpa [N] using hj)
    have hj0 : (0:ℝ) ≤ j := by positivity
    have hf2 : f = 2*n := by dsimp [f]; rw [hn]; push_cast; ring
    have h : |2*(j:ℝ)-n| ≤ n := abs_le.mpr ⟨by linarith only [hj0],by linarith only [hl]⟩
    dsimp [ω]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hf]
    apply (div_le_iff₀ hf).mpr
    calc
      _ ≤ (n:ℝ)*Real.pi := mul_le_mul_of_nonneg_right h Real.pi_pos.le
      _ ≤ _ := by change (n:ℝ)*Real.pi ≤ 1.572*f; rw [hf2]; linarith only [mul_le_mul_of_nonneg_left Real.pi_lt_d4.le (Nat.cast_nonneg n)]
  let M := avg (fun j => ω j ^ 2)
  have moment : 0.82 ≤ M ∧ M ≤ 0.85 := by
    clear * - hfc hn
    have raw (c : ℝ) (n' : ℕ) : 3*(∑ j ∈ Finset.range n', (2*(j:ℝ)-c)^2) =
        2*(n':ℝ)*(n'-1)*(2*n'-1) - 6*c*n'*(n'-1) + 3*n'*c^2 := by
      induction n' with
      | zero => simp
      | succ a ih => rw [Finset.sum_range_succ,Nat.cast_succ]; linear_combination ih
    have hraw := raw n (n+1)
    push_cast at hraw
    have hfid : f = 2*n := by dsimp [f]; rw [hn]; push_cast; ring
    have n64 : (64:ℝ) ≤ n := by exact_mod_cast (show 64 ≤ n by omega)
    have em : M = Real.pi^2*((n:ℝ)+2)/(12*n) := by
      dsimp [M,avg,ω,m,N]
      simp only [div_pow,mul_pow,← Finset.sum_div,← Finset.sum_mul,Nat.cast_add,Nat.cast_one]
      have hh : (∑ j ∈ Finset.range (n+1), (2*(j:ℝ)-n)^2) = ((n:ℝ)+1)*n*(n+2)/3 := by linarith only [hraw]
      rw [hh,hfid]
      have hn0 : (n:ℝ) ≠ 0 := by linarith only [n64]
      field_simp
      <;> ring
    rw [em]
    have pos : 0 < 12*(n:ℝ) := by linarith only [n64]
    have lb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) Real.pi_gt_d2.le 2
    have ub := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
    constructor
    · apply (le_div_iff₀ pos).mpr
      linarith only [mul_le_mul_of_nonneg_right lb (show 0 ≤ (n:ℝ)+2 by positivity),n64]
    · apply (div_le_iff₀ pos).mpr
      linarith only [mul_le_mul_of_nonneg_right ub (show 0 ≤ (n:ℝ)+2 by positivity),n64]
  let D := fun y : ℝ => avg fun j => Real.cos (ω j*y)
  let D1 := fun y : ℝ => avg fun j => -ω j*Real.sin (ω j*y)
  let D2 := fun y : ℝ => avg fun j => -(ω j)^2*Real.cos (ω j*y)
  let D3 := fun y : ℝ => avg fun j => (ω j)^3*Real.sin (ω j*y)
  have avgD (g g' : ℕ → ℝ → ℝ) (y : ℝ) (p : ∀ j, HasDerivAt (g j) (g' j y) y) :
      HasDerivAt (fun z => avg (fun j => g j z)) (avg (fun j => g' j y)) y :=
    (HasDerivAt.fun_sum (fun j _ => p j)).div_const m
  have arg (j : ℕ) (y : ℝ) : HasDerivAt (fun z => ω j*z) (ω j) y := by
    simpa using (hasDerivAt_id y).const_mul (ω j)
  have d0 (y : ℝ) : HasDerivAt D (D1 y) y := by
    apply avgD (fun j z => Real.cos (ω j*z)) (fun j z => -ω j*Real.sin (ω j*z)) y
    intro j
    apply (arg j y).cos.congr_deriv
    ring
  have d1 (y : ℝ) : HasDerivAt D1 (D2 y) y := by
    apply avgD (fun j z => -ω j*Real.sin (ω j*z)) (fun j z => -(ω j)^2*Real.cos (ω j*z)) y
    intro j
    apply (((arg j y).sin).const_mul _).congr_deriv
    ring
  have d2 (y : ℝ) : HasDerivAt D2 (D3 y) y := by
    apply avgD (fun j z => -(ω j)^2*Real.cos (ω j*z)) (fun j z => (ω j)^3*Real.sin (ω j*z)) y
    intro j
    apply (((arg j y).cos).const_mul _).congr_deriv
    ring
  let H := fun y : ℝ => D y^4
  let H1 := fun y : ℝ => 4*D y^3*D1 y
  let H2 := fun y : ℝ => 12*D y^2*D1 y^2 + 4*D y^3*D2 y
  let H3 := fun y : ℝ => 24*D y*D1 y^3 + 36*D y^2*D1 y*D2 y + 4*D y^3*D3 y
  have hd0 (y : ℝ) : HasDerivAt H (H1 y) y := by
    apply ((d0 y).pow 4).congr_deriv
    dsimp [H1] <;> ring
  have hd1 (y : ℝ) : HasDerivAt H1 (H2 y) y := by
    apply ((((d0 y).pow 3).const_mul 4).mul (d1 y)).congr_deriv
    dsimp only [H2,Pi.pow_apply]; ring
  have hd2 (y : ℝ) : HasDerivAt H2 (H3 y) y := by
    apply (((((d0 y).pow 2).const_mul 12).mul ((d1 y).pow 2)).add
      ((((d0 y).pow 3).const_mul 4).mul (d2 y))).congr_deriv
    dsimp only [H3,Pi.pow_apply]; ring
  have hz1 : |z| < 1 := hz.trans_le ((div_le_iff₀ hf).mpr (by linarith only [show (128:ℝ) ≤ fc by exact_mod_cast hfc]))
  let y := f*z
  have hy : |y| ≤ 0.165 := by
    dsimp [y]; rw [abs_mul,abs_of_pos hf,mul_comm]
    linarith only [(lt_div_iff₀ hf).mp hz]
  have keq : Filter.EventuallyEq (nhds z) (kernel fc) (fun z => H (f*z)) := by
    filter_upwards [gt_mem_nhds ((abs_lt.mp hz1).2),lt_mem_nhds ((abs_lt.mp hz1).1)] with a h₁ h₂
    rw [cosineForm fc n hn a (abs_lt.mpr ⟨h₂,h₁⟩)]
    dsimp [H,D,avg,ω,m,N]
    push_cast
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    field_simp [show f ≠ 0 from hf.ne']
  have sc (a : ℝ) : HasDerivAt (fun z => f*z) f a := by simpa using (hasDerivAt_id a).const_mul f
  have e1 : deriv (fun a => H (f*a)) = fun a => H1 (f*a)*f := funext fun a => ((hd0 _).comp a (sc a)).deriv
  have e2 : deriv (fun a => H1 (f*a)*f) = fun a => H2 (f*a)*f*f := funext fun a =>
    (((hd1 _).comp a (sc a)).mul_const f).deriv
  have e3 : deriv (fun a => H2 (f*a)*f*f) z = H3 y*f*f*f :=
    ((((hd2 _).comp z (sc z)).mul_const f).mul_const f).deriv
  have hJ : deriv (deriv (kernel fc)) z = H2 y*f^2 := by
    change deriv (deriv (kernel fc)) z = _
    rw [keq.deriv.deriv_eq,e1,e2]
    dsimp [y]; ring
  have hL : deriv (deriv (deriv (kernel fc))) z = H3 y*f^3 := by
    change deriv (deriv (deriv (kernel fc))) z = _
    rw [keq.deriv.deriv.deriv_eq,e1,e2,e3]; ring
  clear * - hJ hL fm avgc avgscale avgle avabs moment ωbound hy hf
  clear_value ω
  have angb (j : ℕ) (hj : j ∈ Finset.range N) : |ω j*y| ≤ 0.26 := by
    rw [abs_mul]
    exact (mul_le_mul (ωbound j hj) hy (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have clo (j : ℕ) (hj : j ∈ Finset.range N) : 0.96 ≤ Real.cos (ω j*y) := by
    have small := pow_le_pow_left₀ (abs_nonneg _) (angb j hj) 2
    rw [sq_abs] at small
    linarith only [Real.one_sub_sq_div_two_le_cos (x := ω j*y),small]
  have dlow : 0.96 ≤ D y := (avgc _).symm.le.trans (avgle clo)
  have dhigh : D y ≤ 1 := (avgle (fun j _ => Real.cos_le_one (ω j*y))).trans (avgc _).le
  have abD : |D y| ≤ 1 := by rwa [abs_of_nonneg (by linarith only [dlow] : 0 ≤ D y)]
  have bound1 (j : ℕ) : |-ω j*Real.sin (ω j*y)| ≤ 0.165*(ω j)^2 := by
    rw [abs_mul,abs_neg]
    calc
      _ ≤ |ω j| *|ω j*y| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
      _ = |y| *(ω j)^2 := by rw [abs_mul,← sq_abs (ω j)]; ring
      _ ≤ _ := by gcongr
  have abD1 : |D1 y| ≤ 0.141 := by
    have hh := (avabs _).trans (avgle fun j _ => bound1 j)
    rw [avgscale] at hh
    change |D1 y| ≤ 0.165*M at hh
    linarith only [hh,moment.2]
  have abD2 : |D2 y| ≤ 0.85 := by
    refine ((avabs _).trans (avgle (h := fun j => (ω j)^2) ?_)).trans moment.2
    intro j _
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (sq_nonneg _)).trans (mul_one _).le
  have d2up : D2 y ≤ -0.787 := by
    have h : D2 y ≤ avg (fun j => (-0.96)*(ω j)^2) := by
      apply avgle
      intro j hj
      linarith only [mul_le_mul_of_nonneg_right (clo j hj) (sq_nonneg (ω j))]
    rw [avgscale] at h
    change D2 y ≤ -0.96*M at h
    linarith only [h,moment.1]
  have abD3 : |D3 y| ≤ 4 := by
    apply (avabs _).trans ((avgle (h := fun _ => 4) ?_).trans (avgc _).le)
    intro j hj
    rw [abs_mul,abs_pow]
    have h := pow_le_pow_left₀ (abs_nonneg _) (ωbound j hj) 3
    have v : |Real.sin (ω j*y)| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
    exact (mul_le_mul h v (abs_nonneg _) (by norm_num)).trans (by norm_num)
  clear * - hJ hL hf abD abD1 abD2 abD3 d2up dlow dhigh
  have H2b : -3.6 ≤ H2 y ∧ H2 y ≤ -2.4 := by
    clear * - dlow dhigh abD1 abD2 d2up
    clear_value D D1 D2
    have nonneg : 0 ≤ D y := by linarith only [dlow]
    have dcu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.96) dlow 3
    have dcu' := pow_le_pow_left₀ nonneg dhigh 3
    have pospart : 0 ≤ 12*D y^2*D1 y^2 := by positivity
    have sqp : 12*D y^2*D1 y^2 ≤ 12*1^2*(0.141:ℝ)^2 := by
      rw [← sq_abs (D1 y)]
      gcongr
    dsimp [H2]
    constructor
    · linarith only [pospart,mul_le_mul_of_nonneg_left (abs_le.mp abD2).1 (pow_nonneg nonneg 3),dcu']
    · linarith only [sqp,mul_le_mul_of_nonneg_left d2up (pow_nonneg nonneg 3),dcu]
  have H3b : |H3 y| ≤ 22 := by
    clear * - abD abD1 abD2 abD3
    clear_value D D1 D2 D3
    dsimp [H3]
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) le_rfl).trans
    simp only [abs_mul,abs_pow,Nat.abs_ofNat]
    calc
      _ ≤ 24*1*0.141^3 + 36*1^2*0.141*0.85 + 4*1^3*(4:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  refine ⟨?_,?_,?_⟩
  · change |deriv (deriv (kernel fc)) z + 3*f^2| ≤ 0.6*f^2
    rw [hJ,← add_mul,abs_mul,abs_of_nonneg (sq_nonneg f)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact abs_le.mpr ⟨by linarith only [H2b.1],by linarith only [H2b.2]⟩
  · rw [hJ,abs_mul,abs_of_nonneg (sq_nonneg f)]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith only [H2b.1],by linarith only [H2b.2]⟩) (sq_nonneg _)
  · rw [hL,abs_mul,abs_of_nonneg (pow_nonneg hf.le 3)]
    exact mul_le_mul_of_nonneg_right H3b (pow_nonneg hf.le 3)

end AetherNearSpike

namespace AetherAway
open MeasureTheory SuperResolution
theorem tail (z : ℝ) (hz : 0 < z) (N : ℕ) :
    (∑ j ∈ Finset.range N, 1/(z+j+1)^4) ≤ 1/(3*z^3)-1/(3*(z+N)^3) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have pos : 0 < z + N := by positivity
    have step (y : ℝ) (hy : 0 < y) :
        1/(y+1)^4 ≤ 1/(3*y^3) - 1/(3*(y+1)^3) := by
      field_simp
      nlinarith [sq_nonneg y, pow_pos hy 3]
    rw [← add_assoc]; linarith [step (z+N) pos]

theorem sin_quint {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x-x^3/6+x^5/120 := by
  have cos4 (u : ℝ) (hu : 0 ≤ u) : Real.cos u ≤ 1-u^2/2+u^4/24 := by
    let g := fun t : ℝ => 1-t^2/2+t^4/24-Real.cos t
    have der (t : ℝ) : deriv g t = -t+t^3/6+Real.sin t := by
      simp (disch := fun_prop) [g];ring
    have mono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
      intro t ht
      rw [interior_Ici] at ht
      rw [der]
      linarith only [Real.sin_ge_sub_cube (show 0 ≤ t from (show 0 < t from ht).le)]
    have h := mono (show (0:ℝ) ∈ Set.Ici 0 from by simp) (Set.mem_Ici.mpr hu) hu
    simpa [g] using h
  let g := fun t : ℝ => t-t^3/6+t^5/120-Real.sin t
  have der (t : ℝ) : deriv g t = 1-t^2/2+t^4/24-Real.cos t := by
    simp (disch := fun_prop) [g];ring
  have mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [der]; linarith only [cos4 t (show 0 ≤ t from (show 0 < t from ht).le)]
  have h := mono (show (0:ℝ) ∈ Set.Ici 0 from by simp) (Set.mem_Ici.mpr hx) hx
  simpa [g] using h

theorem center_slope {fc n : ℕ} (hn : fc=n+n) {t : ℝ} (ht : |t| < 1) :
    let m : ℝ := n+1
    |deriv (kernel fc) t| ≤ 13.2*m^2*|t| := by
  clear * - hn ht
  classical
  let m : ℝ := n+1
  let ran := Finset.range (n+1)
  let ω (j : ℕ) := (2*(j:ℝ)-(n:ℝ))*Real.pi
  let B (x : ℝ) := (∑ j ∈ ran, Real.cos (ω j*x))/m
  let B1 (x : ℝ) := (∑ j ∈ ran, -ω j*Real.sin (ω j*x))/m
  have hm : 0 < m := by dsimp [m];positivity
  have raw (c : ℝ) (k : ℕ) : 3*(∑ j ∈ Finset.range k, (2*(j:ℝ)-c)^2) =
      2*(k:ℝ)*(k-1)*(2*k-1) - 6*c*k*(k-1) + 3*k*c^2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,Nat.cast_succ];linear_combination ih
  have moment : (∑ j ∈ ran,(ω j)^2)/m ≤ 3.3*m^2 := by
    have h := raw n (n+1)
    push_cast at h
    have hsum : (∑ j ∈ ran,(2*(j:ℝ)-n)^2) = ((n:ℝ)+1)*n*(n+2)/3 := by dsimp [ran];linarith only [h]
    simp only [ω,mul_pow,←Finset.sum_mul,hsum]
    rw [show ((n:ℝ)+1)*n*(n+2)/3*Real.pi^2/m = (n:ℝ)*(n+2)*Real.pi^2/3 by dsimp [m];field_simp <;> ring]
    have hp : Real.pi^2 ≤ 9.9 := by nlinarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2]
    dsimp [m]
    nlinarith only [mul_nonneg (show 0 ≤ (n:ℝ)*(n+2) by positivity) (sub_nonneg.mpr hp)]
  have b0 : |B t| ≤ 1 := by
    dsimp [B];rw [abs_div,abs_of_pos hm]
    apply (div_le_one hm).2
    calc _ ≤ ∑ j ∈ ran, |Real.cos (ω j*t)| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _ ∈ ran, (1:ℝ) := Finset.sum_le_sum fun j _ => abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
         _ = m := by simp [m,ran]
  have b1 : |B1 t| ≤ 3.3*m^2*|t| := by
    have cb (j : ℕ) : |-ω j*Real.sin (ω j*t)| ≤ (ω j)^2*|t| := by
      rw [abs_mul,abs_neg]
      calc _ ≤ |ω j| * |ω j*t| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
           _ = _ := by rw [abs_mul (ω j) t,←sq_abs (ω j)];ring
    dsimp [B1];rw [abs_div,abs_of_pos hm]
    calc _ ≤ (∑ j ∈ ran,(ω j)^2*|t|)/m := div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => cb j))) hm.le
         _ = ((∑ j ∈ ran,(ω j)^2)/m)*|t| := by rw [←Finset.sum_mul];ring
         _ ≤ _ := mul_le_mul_of_nonneg_right moment (abs_nonneg _)
  have der : HasDerivAt B (B1 t) t := by
    apply (HasDerivAt.fun_sum (fun j (_ : j ∈ ran) => ?_)).div_const m
    have h := ((hasDerivAt_id t).const_mul (ω j)).cos
    apply h.congr_deriv
    simp only [id_eq,mul_one];ring
  have ev : kernel fc =ᶠ[nhds t] (fun x => B x^4) := by
    filter_upwards [gt_mem_nhds (abs_lt.mp ht).2,lt_mem_nhds (abs_lt.mp ht).1] with x hx hx'
    rw [AetherNearSpike.cosineForm fc n hn x (abs_lt.mpr ⟨hx',hx⟩)]
  have d := ((der.pow 4).congr_of_eventuallyEq ev).deriv
  change |deriv (kernel fc) t| ≤ 13.2*m^2*|t|
  rw [d]
  simp only [Nat.cast_ofNat,Nat.reduceSub,abs_mul,abs_pow,show |(4:ℝ)| = 4 by norm_num]
  have hpow := pow_le_pow_left₀ (abs_nonneg _) b0 3
  have h1 : |B t|^3 ≤ 1 := by simpa using hpow
  calc _ ≤ 4*1*(3.3*m^2*|t|) := mul_le_mul (by gcongr) b1 (abs_nonneg _) (by norm_num)
       _ = _ := by ring

theorem den_lower (m x d : ℝ) (hm65 : 65 ≤ m) (hd : 0 < d) (hdh : d ≤ 1/2)
    (hdx : d ≤ x) (hxm : x ≤ m/2) :
    3.1*d ≤ m*Real.sin (Real.pi*x/m) ∧ 2*x ≤ m*Real.sin (Real.pi*x/m) := by
  have mm : 0 < m := by linarith
  have hx : 0 < x := hd.trans_le hdx
  let u := Real.pi*d/m
  have hu : 0 < u := by dsimp [u]; positivity
  have um : u*m = Real.pi*d := div_mul_cancel₀ _ mm.ne'
  have us : u ≤ 1/10 := by
    apply (div_le_iff₀ mm).mpr
    nlinarith [mul_lt_mul_of_pos_right Real.pi_lt_four hd]
  have cub := Real.sin_gt_sub_cube hu
  have u3 : u^3 ≤ (1/10 : ℝ)^2*u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr us) (mul_nonneg hu.le (by linarith : 0 ≤ 1/10 + u))]
  have line : 0.99*u ≤ Real.sin u := by linarith
  have xt : Real.pi*x/m ≤ Real.pi/2 := (div_le_iff₀ mm).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hxm Real.pi_pos.le])
  have mono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ u)
    xt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdx Real.pi_pos.le) mm.le)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (line.trans mono) mm.le,
      mul_lt_mul_of_pos_right Real.pi_gt_d2 hd, congrArg (fun y : ℝ => 0.99*y) um]
  · have ch := Real.mul_le_sin (by positivity : 0 ≤ Real.pi*x/m) xt
    have q := mul_le_mul_of_nonneg_right ch mm.le
    calc
      2*x = (2/Real.pi*(Real.pi*x/m))*m := by field_simp
      _ ≤ Real.sin (Real.pi*x/m)*m := q
      _ = _ := mul_comm _ _

theorem side_sum (T : Finset ℝ) (x : ℝ → ℝ) (cap : ℕ → ℝ)
    (hc : ∀ j, 0 ≤ cap j) (hx : ∀ i ∈ T, 0 ≤ x i)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ |x i-x j|)
    (C : ℝ) (bound : ∀ N, ∑ j ∈ Finset.range N, cap j ≤ C) :
    ∑ i ∈ T, cap ⌊x i⌋₊ ≤ C := by
  classical
  let bin (i : ℝ) := ⌊x i⌋₊
  have inject : ∀ i ∈ T, ∀ j ∈ T, bin i = bin j → i = j := by
    intro i hi j hj he
    by_contra hne
    have s := sep i hi j hj hne
    have li := Nat.floor_le (hx i hi)
    have lj := Nat.floor_le (hx j hj)
    have ui := Nat.lt_floor_add_one (x i)
    have uj := Nat.lt_floor_add_one (x j)
    change ⌊x i⌋₊ = ⌊x j⌋₊ at he
    rw [he] at li ui
    exact (not_lt_of_ge s) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  let N := T.sup bin + 1
  have inc : T.image bin ⊆ Finset.range N := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
  calc
    _ = ∑ j ∈ T.image bin, cap j := (Finset.sum_image (fun i hi j hj h => inject i hi j hj h)).symm
    _ ≤ ∑ j ∈ Finset.range N, cap j := Finset.sum_le_sum_of_subset_of_nonneg inc (fun j _ _ => hc j)
    _ ≤ C := bound N

theorem den_log {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (hx' : x ≤ m/2) :
    0 ≤ Real.pi * Real.cos (Real.pi*x/m) ∧
    x*(Real.pi * Real.cos (Real.pi*x/m)) ≤ m*Real.sin (Real.pi*x/m) := by
  clear * - hm hx hx'
  let u := Real.pi*x/m
  have hu : 0 < u := by dsimp [u]; positivity
  have hh : u ≤ Real.pi/2 := (div_le_iff₀ hm).mpr (by
    linarith only [mul_le_mul_of_nonneg_left hx' Real.pi_pos.le])
  have hc := Real.cos_nonneg_of_mem_Icc (show u ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith only [hu,Real.pi_pos],hh⟩)
  have uu : u * Real.cos u ≤ Real.sin u := by
    rcases hh.lt_or_eq with h|h
    · have htan := Real.le_tan hu.le h
      rw [Real.tan_eq_sin_div_cos] at htan
      exact (le_div_iff₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hu,Real.pi_pos],h⟩)).mp htan
    · simp [h]
  refine ⟨mul_nonneg Real.pi_pos.le hc, ?_⟩
  calc
    x*(Real.pi * Real.cos u) = m*(u*Real.cos u) := by dsimp [u]; field_simp
                                                       <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left uu hm.le

theorem casesAux (u w : ℝ) (W x : ℝ → ℝ) (Q : Prop)
    (upos : 0.08245 ≤ u) (far : ¬ 0.45 ≤ u) :
  let p : ℝ := 22/7
  let major (d : ℝ) := (1.009+0.01647*(4*p+4/d))/(3.1*d)^4
  let tailSum (d : ℝ) := (1.009+0.01647*(4*p+4/(d+3)))/16*
    (1/(d+3)^4+1/(3*(d+3)^3))
  let side (d : ℝ) := (1.009*0.708^4+0.01647*(4*p*0.708^3+4*0.708^4/d))/(3.1*d)^4
  (∀ (l h a k : ℝ) (hl : l ≤ u) (hh : u ≤ h) (hhalf : h ≤ 1/2)
      (ha : 0 ≤ a) (a2 : a*h^2 ≤ 1) (hcoef : a+0.0004+0.82*h^2 ≤ 1.6447)
      (hk : k ≤ 4*a-6*a^2*h^2) (kp : 0 ≤ k) (decr : 0.01647*13.2 ≤ 1.009*k*(2*l)),
      w ≤ 1.009*(1-k*l^2)+0.01647*13.2*l) →
  (∀ (h K P : ℝ) (hh : u ≤ h) (dh : 0.5 ≤ 1-h) (hu : 1-h ≤ 1)
      (hk : 0 ≤ K) (center : w ≤ P)
      (first : ∀ s, 1-h ≤ |x s| → W s ≤ K)
      (budget : P+2*(K+major (1-h+1)+major (1-h+2)+tailSum (1-h)) < 1),
      Q) →
  (∀ s d, 0.75 ≤ d → d ≤ 1 → d ≤ |x s| → W s ≤ max (side d) (major 1.25)) →
  (∀ s d, 0 < d → d ≤ 4 → d ≤ |x s| → W s ≤ major d) → Q := by
  intro p major tailSum side peak finish sideBound broad
  by_cases upper : u ≤ 0.1
  · have lower : 0.08245 ≤ u := by linarith only [upos]
    have cp := peak 0.08245 0.1 1.636 6.37 lower upper (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply finish 0.1 (max (side (1-0.1)) (major 1.25)) _ upper (by norm_num) (by norm_num) (by norm_num [side,major,p]) cp
    · intro s hs
      exact sideBound s _ (by norm_num) (by norm_num) hs
    · norm_num [side,major,tailSum,p]
  have prev : 0.1 < u := lt_of_not_ge upper
  by_cases upper : u ≤ 0.15
  · have lower : 0.1 ≤ u := by linarith only [prev]
    have cp := peak 0.1 0.15 1.625 6.05 lower upper (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply finish 0.15 (max (side (1-0.15)) (major 1.25)) _ upper (by norm_num) (by norm_num) (by norm_num [side,major,p]) cp
    · intro s hs
      exact sideBound s _ (by norm_num) (by norm_num) hs
    · norm_num [side,major,tailSum,p]
  have prev : 0.15 < u := lt_of_not_ge upper
  by_cases upper : u ≤ 0.25
  · have lower : 0.15 ≤ u := by linarith only [prev]
    have cp := peak 0.15 0.25 1.59 5.35 lower upper (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply finish 0.25 (max (side (1-0.25)) (major 1.25)) _ upper (by norm_num) (by norm_num) (by norm_num [side,major,p]) cp
    · intro s hs
      exact sideBound s _ (by norm_num) (by norm_num) hs
    · norm_num [side,major,tailSum,p]
  have prev : 0.25 < u := lt_of_not_ge upper
  by_cases upper : u ≤ 0.35
  · have lower : 0.25 ≤ u := by linarith only [prev]
    have cp := peak 0.25 0.35 1.54 4.4 lower upper (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply finish 0.35 (major (1-0.35)) _ upper (by norm_num) (by norm_num) (by norm_num [side,major,p]) cp
    · intro s hs
      exact broad s _ (by norm_num) (by norm_num) hs
    · norm_num [side,major,tailSum,p]
  have prev : 0.35 < u := lt_of_not_ge upper
  by_cases upper : u ≤ 0.4
  · have lower : 0.35 ≤ u := by linarith only [prev]
    have cp := peak 0.35 0.4 1.50 3.8 lower upper (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply finish 0.4 (major (1-0.4)) _ upper (by norm_num) (by norm_num) (by norm_num [side,major,p]) cp
    · intro s hs
      exact broad s _ (by norm_num) (by norm_num) hs
    · norm_num [side,major,tailSum,p]
  have prev : 0.4 < u := lt_of_not_ge upper
  by_cases upper : u ≤ 0.45
  · have lower : 0.4 ≤ u := by linarith only [prev]
    have cp := peak 0.4 0.45 1.47 3.2 lower upper (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply finish 0.45 (major (1-0.45)) _ upper (by norm_num) (by norm_num) (by norm_num [side,major,p]) cp
    · intro s hs
      exact broad s _ (by norm_num) (by norm_num) hs
    · norm_num [side,major,tailSum,p]
  have prev : 0.45 < u := lt_of_not_ge upper
  exact False.elim (far prev.le)

theorem window (z : ℝ) (angle : |z-Real.pi| ≤ Real.pi/4) : |Real.sin z| ≤ 0.708 := by
  have a := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos,abs_nonneg (z-Real.pi)] :
      -(Real.pi/2) ≤ |z-Real.pi|) (by linarith [Real.pi_pos] : Real.pi/4 ≤ Real.pi/2) angle
  have hh : 0 ≤ Real.sin (abs (z-Real.pi)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [angle,Real.pi_pos])
  rw [← abs_of_nonneg hh] at a
  have ab (z : ℝ) : abs (Real.sin |z|) = |Real.sin z| := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Real.sin_neg,abs_neg]
  rw [ab,Real.sin_sub_pi,abs_neg,Real.sin_pi_div_four] at a
  by_contra! hhx
  nlinarith only [a,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2,
    mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1.416) (show 1.416 < Real.sqrt 2 by linarith)]

theorem closeBound (fc : ℕ) (hfc : 128 ≤ fc) (hev : Even fc)
  (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1)
  (hsep : ENNReal.ofReal (1 / ((fc:ℝ)/2+1)) ≤ minSep (circlePts T))
  (v : ℝ → ℂ) (hv : ∀ t ∈ T, ‖v t‖ = 1) (α β : ℝ → ℂ) (hαβ : IsInterpCoeff fc T v α β)
  (τ : ℝ) (hτ : τ ∈ T) (t : ℝ)
  (h0 : 0 < dist (t : UnitAddCircle) (τ : UnitAddCircle))
  (h1 : dist (t : UnitAddCircle) (τ : UnitAddCircle) ≤ 0.1649 / fc) :
  ‖dualPoly fc T α β t‖ < 1 := by as_aux_lemma =>
  classical
  have hf : (0 : ℝ) < fc := by exact_mod_cast (show 0 < fc by omega)
  let u : ℝ := t - (round (t - τ) : ℤ)
  have lift_dist : |u - τ| = dist (t : UnitAddCircle) (τ : UnitAddCircle) := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
    congr 1
    dsimp [u]
    ring
  have kernel_period := AetherNearSpike.periodicKernel fc hev
  have deriv_period : Function.Periodic (deriv (kernel fc)) 1 := by
    intro x
    rw [← deriv_comp_add_const]
    exact congrArg (fun f : ℝ → ℝ => deriv f x) (funext kernel_period)
  have q_period : Function.Periodic (dualPoly fc T α β) 1 := by
    intro x
    simp only [dualPoly, show ∀ s : ℝ, x + 1 - s = (x - s) + 1 by intro s; ring,
      kernel_period _, deriv_period _]
  have lift_value : dualPoly fc T α β u = dualPoly fc T α β t := by
    simpa [u] using q_period.sub_int_mul_eq (x := t) (round (t - τ))
  rw [← lift_value]
  have near : 0 < |u - τ| ∧ |u - τ| ≤ 0.1649 / fc := lift_dist ▸ ⟨h0, h1⟩
  obtain ⟨n, hn⟩ := hev
  have ks : ContDiff ℝ (3:ℕ) (kernel fc) := by
    apply contDiff_iff_contDiffAt.mpr
    intro a
    let z : ℝ := (round a : ℤ)
    let G := fun y : ℝ => ((∑ j ∈ Finset.range (n+1), Real.cos (((2*(j:ℝ)-(n:ℝ))*Real.pi)*(y-z))) / ((n:ℝ)+1))^4
    have sm : ContDiff ℝ (3:ℕ) G := by dsimp only [G]; fun_prop
    apply sm.contDiffAt.congr_of_eventuallyEq
    have ball : |a-z| < 1 := (abs_sub_round a).trans_lt (by norm_num)
    have co : Continuous (fun y : ℝ => |y-z|) := (continuous_id.sub continuous_const).abs
    filter_upwards [(isOpen_lt co continuous_const).mem_nhds ball] with y hy
    have shift : kernel fc (y-z) = kernel fc y := by simpa only [z,mul_one] using kernel_period.sub_int_mul_eq (x := y) (round a)
    exact shift.symm.trans (AetherNearSpike.cosineForm fc n hn (y-z) hy)
  have kd2 := ks.deriv' (n := (2:ℕ))
  have kdiff := ks.differentiable (by norm_num)
  have kdiff' := kd2.differentiable (by norm_num)
  have dq (x : ℝ) : HasDerivAt (dualPoly fc T α β) (dualPolyDeriv fc T α β x) x := by
    apply HasDerivAt.fun_sum
    intro s hs
    exact (((kdiff (x-s)).hasDerivAt.comp_sub_const x s).ofReal_comp.const_mul (α s)).add
      ((((kdiff' (x-s)).hasDerivAt.comp_sub_const x s).ofReal_comp.const_mul (β s)))
  let q := dualPoly fc T α β
  let d := dualPolyDeriv fc T α β
  let w := q u
  by_cases hw : w = 0
  · change ‖w‖ < 1
    simp [hw]
  have wp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let k := 3 * (fc : ℝ)^2
  let c := inner ℝ w (v τ)
  let B := k * (c - ‖w‖)
  let F := fun x : ℝ => inner ℝ w (q x) + B * (x-τ)^2/2
  have Fd (x : ℝ) : HasDerivAt F (inner ℝ w (d x) + B * (x-τ)) x := by
    have hi := (hasDerivAt_const x w).inner ℝ (dq x)
    have hp := (((((hasDerivAt_id x).sub_const τ).pow 2).const_mul B).div_const 2)
    apply (hi.add hp).congr_deriv
    simp [d]
    ring
  have stationary : HasDerivAt F 0 τ := by
    simpa [d,(hαβ τ hτ).2] using Fd τ
  have Fdiff (x : ℝ) := (Fd x).differentiableAt
  have Fpeak : F τ = c := by simp [F,q,c,(hαβ τ hτ).1]
  let r : ℝ := 0.1649 / fc
  let I := Set.Ioo (τ - r) (τ + r)
  have hr : 0 < r := by dsimp [r]; positivity
  have inside : τ ∈ I := ⟨by linarith only [hr], by linarith only [hr]⟩
  have limit := abs_le.mp near.2
  change -r ≤ u - τ ∧ u - τ ≤ r at limit
  suffices bend : ∀ x ∈ I, deriv (deriv F) x < 0 by
    let J := Set.Icc (τ-r) (τ+r)
    have cu : u ∈ J := ⟨by linarith only [limit.1],by linarith only [limit.2]⟩
    have ct : τ ∈ J := ⟨inside.1.le,inside.2.le⟩
    have conc : StrictConcaveOn ℝ J F := strictConcaveOn_of_deriv2_neg (convex_Icc ..)
      (fun x _ => (Fdiff x).continuousAt.continuousWithinAt)
      (fun x hx => bend x (by simpa only [J,interior_Icc] using hx))
    have dec : F u < F τ := by
      rcases lt_trichotomy u τ with h | h | h
      · have h' := conc.lt_slope_of_hasDerivAt cu ct h stationary
        rw [slope_def_field] at h'
        exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr h)).mp h')
      · exact False.elim (by simpa [h] using near.1)
      · have h' := conc.slope_lt_of_hasDerivAt ct cu h stationary
        rw [slope_def_field] at h'
        exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ (sub_pos.mpr h)).mp h')
    rw [Fpeak] at dec
    change ‖w‖ < 1
    change inner ℝ w w + B * (u-τ)^2/2 < c at dec
    rw [real_inner_self_eq_norm_sq] at dec
    have hc : c ≤ ‖w‖ := by simpa [c,hv τ hτ] using real_inner_le_norm w (v τ)
    have hsmall := (le_div_iff₀ hf).mp near.2
    have hab := pow_le_pow_left₀ (mul_nonneg (abs_nonneg (u-τ)) hf.le) hsmall 2
    rw [mul_pow,sq_abs] at hab
    have hk : 0 ≤ 1-k*(u-τ)^2/2 := by dsimp [k]; linarith only [hab]
    dsimp [B] at dec
    linarith only [dec,mul_nonneg (sub_nonneg.mpr hc) hk, sq_nonneg (‖w‖-1)]
  intro x hx
  let dd := fun y => ∑ s ∈ T, (α s * ((deriv (deriv (kernel fc)) (y-s) : ℝ) : ℂ) +
    β s * ((deriv (deriv (deriv (kernel fc))) (y-s) : ℝ) : ℂ))
  have dder : HasDerivAt d (dd x) x := by
    apply HasDerivAt.fun_sum
    intro s hs
    exact (((kdiff' (x-s)).hasDerivAt.comp_sub_const x s).ofReal_comp.const_mul (α s)).add
      (((kd2.differentiable_deriv_two (x-s)).hasDerivAt.comp_sub_const x s).ofReal_comp.const_mul (β s))
  have Feq : deriv F = fun y => inner ℝ w (d y) + B * (y-τ) := funext fun y => (Fd y).deriv
  rw [Feq]
  have hh := ((hasDerivAt_const x w).inner ℝ dder).add (((hasDerivAt_id x).sub_const τ).const_mul B)
  apply lt_of_eq_of_lt hh.deriv
  suffices env : ‖dd x + k • v τ‖ < k by
    have hi := (real_inner_le_norm w (dd x + k • v τ)).trans_lt (mul_lt_mul_of_pos_left env wp)
    rw [inner_add_right, real_inner_smul_right] at hi
    change inner ℝ w (dd x) + k*c < _ at hi
    simp only [inner_zero_left,add_zero,mul_one,B]
    linarith only [hi]
  let f : ℝ := fc
  let J := fun s => deriv (deriv (kernel fc)) (x-s)
  let L := fun s => deriv (deriv (deriv (kernel fc))) (x-s)
  let A := fun s => α s * (J s : ℂ) + β s * (L s : ℂ)
  have coeff := SuperResolution.aetherAnyCoefficients fc hfc (by exact ⟨n,hn⟩) T hT hsep v hv α β hαβ
  have beta (s) (hs : s ∈ T) : ‖β s‖ ≤ 0.033/f := by
    apply (le_div_iff₀ hf).mpr
    linarith only [(coeff s hs).2,norm_nonneg (β s)]
  have alpha (s) (hs : s ∈ T) : ‖α s‖ ≤ 1.009 := by
    have h := norm_sub_norm_le (α s) (v s)
    rw [hv s hs] at h
    linarith only [h,(coeff s hs).1]
  change τ - 0.1649/f < x ∧ x < τ + 0.1649/f at hx
  have hz : |x-τ| < 0.1649/f := abs_lt.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  obtain ⟨jc,j0,l0⟩ := AetherNearSpike.centerBounds fc hfc n hn (x-τ) hz
  obtain ⟨sj,sl⟩ := AetherNearSpike.remoteBounds fc hfc ⟨n,hn⟩ ks T hT hsep τ hτ x hz
  change |J τ + k| ≤ _ at jc
  change |J τ| ≤ _ at j0
  change |L τ| ≤ _ at l0
  change ∑ s ∈ T.erase τ, |J s| ≤ _ at sj
  change ∑ s ∈ T.erase τ, |L s| ≤ _ at sl
  have eα := (coeff τ hτ).1
  have eτ := hv τ hτ
  change ‖(∑ s ∈ T, A s) + k • v τ‖ < k
  clear * - A f alpha beta jc j0 l0 sj sl hf hτ eα eτ
  clear_value J L
  have lifted (b : ℂ) (y : ℝ) : ‖b * (y : ℂ)‖ = ‖b‖ * |y| := by simp
  have tail : ‖∑ s ∈ T.erase τ, A s‖ ≤ 1.009*(1.1*f^2) + (0.033/f)*(8*f^3) := calc
    _ ≤ ∑ s ∈ T.erase τ, ‖A s‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ T.erase τ, (1.009*|J s| + (0.033/f)*|L s|) := by
      apply Finset.sum_le_sum
      intro s hs
      apply (norm_add_le _ _).trans
      rw [lifted,lifted]
      exact add_le_add (mul_le_mul_of_nonneg_right (alpha s (Finset.mem_of_mem_erase hs)) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (beta s (Finset.mem_of_mem_erase hs)) (abs_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      gcongr
  have central : ‖A τ + k • v τ‖ ≤ 0.008824*(4*f^2) + (0.033/f)*(22*f^3) + 0.6*f^2 := by
    have id : A τ + k • v τ =
        ((α τ-v τ)*(J τ : ℂ) + β τ*(L τ : ℂ)) + v τ*((J τ+k : ℝ) : ℂ) := by
      simp only [A, Complex.real_smul, Complex.ofReal_add]
      ring
    rw [id]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_add_le _ _).trans
      rw [lifted,lifted]
      exact add_le_add (mul_le_mul eα j0 (abs_nonneg _) (by norm_num))
        (mul_le_mul (beta τ hτ) l0 (abs_nonneg _) (by positivity))
    · rw [lifted,eτ,one_mul]
      exact jc
  change ‖(∑ s ∈ T, A s) + k • v τ‖ < k
  rw [← Finset.sum_erase_add _ _ hτ, add_assoc]
  apply (norm_add_le _ _).trans_lt
  apply (add_le_add tail central).trans_lt
  change _ < 3*f^2
  have fp : 0 < f := hf
  clear * - fp
  field_simp [fp.ne']
  linarith only [pow_pos fp 3]

theorem center_ratio {M u : ℝ} (hm : 65 ≤ M) (hu : 0 < u) (hub : u ≤ 1/2) :
    let p := Real.pi*u
    p*(1-0.0004*u^2) ≤ M*Real.sin (p/M) ∧
    Real.sin p ≤ p*(1-1.6447*u^2+0.82*u^4) := by
  clear * - hm hu hub
  let p := Real.pi*u
  have ppos : 0 < p := mul_pos Real.pi_pos hu
  have mpos : 0 < M := by linarith
  have m2 : (65:ℝ)^2 ≤ M^2 := pow_le_pow_left₀ (by norm_num) hm 2
  have pi2 : Real.pi^2 ≤ 9.87 := by nlinarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2]
  have pi2l : (1.6447:ℝ)*6 ≤ Real.pi^2 := by nlinarith only [pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 2]
  have pi4 : Real.pi^4 ≤ 0.82*120 := by nlinarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 4]
  have c : Real.pi^2/(6*M^2) ≤ 0.0004 := (div_le_iff₀ (by positivity)).2 (by nlinarith only [pi2,m2])
  constructor
  · have h := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube (div_nonneg ppos.le mpos.le)) mpos.le
    change p*(1-0.0004*u^2) ≤ M*Real.sin (p/M)
    apply le_trans _ h
    calc _ ≤ p*(1-Real.pi^2/(6*M^2)*u^2) := by gcongr
         _ = _ := by dsimp [p];field_simp <;> ring
  · change Real.sin p ≤ p*(1-1.6447*u^2+0.82*u^4)
    apply (sin_quint ppos.le).trans
    calc p-p^3/6+p^5/120 = p*(1-Real.pi^2/6*u^2+Real.pi^4/120*u^4) := by dsimp [p];ring
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_left _ ppos.le
           linarith only [mul_nonneg (sub_nonneg.mpr pi2l) (sq_nonneg u),mul_nonneg (sub_nonneg.mpr pi4) (pow_nonneg hu.le 4)]

theorem shiftedRowsAux (T : Finset ℝ) (x : ℝ → ℝ) (sepX : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ |x i-x j|) (U : Finset ℝ) (sub : U ⊆ T) (d : ℝ)
    (low : ∀ s ∈ U, d ≤ |x s|) (cap : ℕ → ℝ) (hc : ∀ j, 0 ≤ cap j)
    (C : ℝ) (bound : ∀ N, ∑ j ∈ Finset.range N, cap j ≤ C) :
    ∑ s ∈ U, cap ⌊|x s|-d⌋₊ ≤ 2*C := by
  classical
  let P := U.filter fun s => 0 ≤ x s
  let N := U.filter fun s => ¬ 0 ≤ x s
  have side (S : Finset ℝ) (hS : S ⊆ U)
      (same : ∀ i ∈ S, ∀ j ∈ S, abs (|x i| - |x j|) = |x i-x j|) :
      ∑ s ∈ S, cap ⌊|x s|-d⌋₊ ≤ C := by
    apply side_sum S (fun s => |x s|-d) cap hc
      (fun i hi => sub_nonneg.mpr (low i (hS hi))) _ C bound
    intro i hi j hj hne
    rw [show |x i| - d - (|x j| - d) = |x i| - |x j| by ring, same i hi j hj]
    exact sepX i (sub (hS hi)) j (sub (hS hj)) hne
  have hp := side P (Finset.filter_subset _ _) (by
    intro i hi j hj
    rw [abs_of_nonneg (Finset.mem_filter.mp hi).2, abs_of_nonneg (Finset.mem_filter.mp hj).2])
  have hn' := side N (Finset.filter_subset _ _) (by
    intro i hi j hj
    rw [abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2),
      abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hj).2), neg_sub_neg, abs_sub_comm])
  have he := Finset.sum_filter_add_sum_filter_not U (fun s => 0 ≤ x s) (fun s => cap ⌊|x s|-d⌋₊)
  change (∑ s ∈ P, _) + (∑ s ∈ N, _) = _ at he
  linarith only [hp, hn', he]

theorem envelopeAux (m : ℝ) (H : ℝ → ℝ) (mm : 0 < m) :
  let A (y : ℝ) := Real.sin (Real.pi*y)^4
  let F (y : ℝ) := m*Real.sin ((Real.pi/m)*y)
  let G (y : ℝ) := Real.pi*Real.cos ((Real.pi/m)*y)
  let B (y : ℝ) := 1/F y^4
  let p : ℝ := 22/7
  (∀ x, HasDerivAt F (G x) x) → (∀ {x}, F x ≠ 0 → H =ᶠ[nhds x] A*B) →
  ∀ {x X L s c : ℝ} (hX : 0 < X) (hXx : X ≤ x) (hxm : x ≤ m/2)
      (hL : 0 < L) (hl : L ≤ F x) (hs : |Real.sin (Real.pi*x)| ≤ s)
      (hc : |Real.cos (Real.pi*x)| ≤ c),
      |H x| ≤ s^4/L^4 ∧ |deriv H x| ≤ (4*p*s^3*c+4*s^4/X)/L^4 := by
  intro A F G B p Fder Hprod x X L s c hX hXx hxm hL hl hs hc
  clear * - hX hXx hxm hL hl hs hc mm Fder Hprod
  have fpos := hL.trans_le hl
  have xpos := hX.trans_le hXx
  have e := Hprod fpos.ne'
  have da : HasDerivAt A (4*Real.sin (Real.pi*x)^3*(Real.cos (Real.pi*x)*Real.pi)) x := by
    have lin : HasDerivAt (fun z : ℝ => Real.pi*z) Real.pi x := by simpa using (hasDerivAt_id x).const_mul Real.pi
    exact (lin.sin.pow 4).congr_deriv (by norm_num)
  have db : HasDerivAt B (-4*(G x/F x)*(1/F x^4)) x := by
    apply ((hasDerivAt_const x (1:ℝ)).div ((Fder x).pow 4) (pow_ne_zero 4 fpos.ne')).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [fpos.ne'] <;> ring
  have dv := ((da.mul db).congr_of_eventuallyEq e).deriv
  obtain ⟨hg,hgx⟩ := den_log mm xpos hxm
  rw [show Real.pi*x/m = Real.pi/m*x by ring] at hg hgx
  change 0 ≤ G x at hg
  change x*G x ≤ F x at hgx
  have rat : G x/F x ≤ 1/X := (div_le_div_iff₀ fpos hX).mpr (by
    linarith only [hgx,mul_le_mul_of_nonneg_right hXx hg])
  have b0 : |B x| ≤ 1/L^4 := by dsimp [B]; rw [abs_of_pos (by positivity)]; gcongr
  have a0 : |A x| ≤ s^4 := by dsimp [A]; rw [abs_pow]; gcongr
  have ps : 0 ≤ p := by norm_num [p]
  have ss := (abs_nonneg _).trans hs
  have cs := (abs_nonneg _).trans hc
  have pp : Real.pi ≤ p := by dsimp [p]; linarith only [Real.pi_lt_d4]
  have a1 : |4*Real.sin (Real.pi*x)^3*(Real.cos (Real.pi*x)*Real.pi)| ≤ 4*p*s^3*c := by
    simp only [abs_mul,abs_pow,show |(4:ℝ)| = 4 by norm_num,abs_of_pos Real.pi_pos]
    calc _ ≤ 4*s^3*(c*p) := by gcongr
         _ = _ := by ring
  have b1 : |-4*(G x/F x)*(1/F x^4)| ≤ (4/X)*(1/L^4) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg hg fpos.le),abs_of_pos (by positivity : 0 < 1/F x^4)]
    norm_num only [abs_neg,show |(4:ℝ)| = 4 by norm_num]
    calc _ ≤ 4*(1/X)*(1/L^4) := by gcongr
         _ = _ := by ring
  constructor
  · rw [e.eq_of_nhds,Pi.mul_apply,abs_mul,div_eq_mul_one_div]
    exact mul_le_mul a0 b0 (abs_nonneg _) (by positivity)
  · rw [dv]
    apply (abs_add_le ..).trans
    simp only [abs_mul (A x),abs_mul _ (B x)]
    calc _ ≤ (4*p*s^3*c)*(1/L^4) + s^4*((4/X)*(1/L^4)) := by gcongr
         _ = _ := by ring

theorem polynomial_drop {M u h a k : ℝ} (hm : 65 ≤ M) (hu : 0 < u) (uh : u ≤ h) (hh : h ≤ 1/2)
    (ha : 0 ≤ a) (a2 : a*h^2 ≤ 1) (hcoef : a+0.0004+0.82*h^2 ≤ 1.6447)
    (hk : k ≤ 4*a-6*a^2*h^2) :
    (Real.sin (Real.pi*u)/(M*Real.sin (Real.pi*u/M)))^4 ≤ 1-k*u^2 := by
  let p := Real.pi*u
  let D := M*Real.sin (p/M)
  have pu : 0 < p := mul_pos Real.pi_pos hu
  have u2 : u^2 ≤ h^2 := pow_le_pow_left₀ hu.le uh 2
  have hpos : 0 ≤ h := hu.le.trans uh
  have hsmall := pow_le_pow_left₀ hpos hh 2
  have hz := center_ratio hm hu (uh.trans hh)
  have low : 0 < 1-0.0004*u^2 := by nlinarith
  have dpos : 0 < D := (mul_pos pu low).trans_le hz.1
  have P : 0 ≤ Real.sin p := Real.sin_nonneg_of_nonneg_of_le_pi pu.le (by dsimp [p];nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (uh.trans hh)),Real.pi_pos])
  have y : 0 ≤ 1-a*u^2 := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left u2 ha).trans a2)
  have ratio : Real.sin p / D ≤ 1-a*u^2 := by
    apply (div_le_iff₀ dpos).2
    calc _ ≤ p*(1-1.6447*u^2+0.82*u^4) := hz.2
         _ ≤ (1-a*u^2)*(p*(1-0.0004*u^2)) := by
           rw [mul_left_comm (1-a*u^2)]
           apply mul_le_mul_of_nonneg_left _ pu.le
           nlinarith only [mul_nonneg (show 0 ≤ 1.6447-a-0.0004-0.82*u^2 by linarith) (sq_nonneg u),mul_nonneg ha (pow_nonneg hu.le 4)]
         _ ≤ _ := mul_le_mul_of_nonneg_left hz.1 y
  have aw : a*u^2 ≤ 1 := sub_nonneg.mp y
  have ax : 0 ≤ a*u^2 := mul_nonneg ha (sq_nonneg u)
  apply (pow_le_pow_left₀ (div_nonneg P dpos.le) ratio 4).trans
  calc (1-a*u^2)^4 ≤ 1-4*a*u^2+6*a^2*u^4 := by
         nlinarith only [mul_nonneg (pow_nonneg ax 3) (show 0 ≤ 4-a*u^2 by linarith)]
       _ ≤ _ := by
         have hk' : k ≤ 4*a-6*a^2*u^2 := by nlinarith only [hk,mul_nonneg (sq_nonneg a) (sub_nonneg.mpr u2)]
         nlinarith only [mul_nonneg (sub_nonneg.mpr hk') (sq_nonneg u)]

theorem rowBudgetAux (T : Finset ℝ) (x W F : ℝ → ℝ)
    (sepX : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ |x i-x j|) :
  let p : ℝ := 22/7
  (∀ (s X L : ℝ) (hX : 0 < X) (hx : X ≤ |x s|)
      (hL : 0 < L) (hl : L ≤ F (abs (x s))), 
      W s ≤ (1.009+0.01647*(4*p+4/X))/L^4) →
  (∀ (s : ℝ) (hx : 0.01 ≤ |x s|),  2*|x s| ≤ F (abs (x s))) →
  ∀ (U : Finset ℝ) (hU : U ⊆ T) (d K : ℝ) (hd : 0.01 ≤ d) (hk : 0 ≤ K)
      (low : ∀ s ∈ U, d ≤ |x s|) (first : ∀ s ∈ U, W s ≤ K), 
      ∑ s ∈ U, W s ≤ 2*(K+
        (1.009+0.01647*(4*p+4/(d+1)))/16*(1/(d+1)^4+1/(3*(d+1)^3))) := by
  classical
  intro p simple chord U hU d K hd hk low first
  have shiftedRows := shiftedRowsAux T x sepX
  let c := (1.009+0.01647*(4*p+4/(d+1)))/16
  let cap (j : ℕ) : ℝ := if j=0 then K else c/(d+j)^4
  have dp : 0 < d := by linarith only [hd]
  have cp : 0 ≤ c := by dsimp [c,p]; positivity
  have env (s : ℝ) (hs : s ∈ U) : W s ≤ cap ⌊|x s|-d⌋₊ := by
    let j := ⌊|x s|-d⌋₊
    change W s ≤ cap j
    by_cases hj : j=0
    · simpa [hj,cap] using first s hs
    have one : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    have fl := Nat.floor_le (sub_nonneg.mpr (low s hs))
    change (j:ℝ) ≤ _ at fl
    have sz : d+j ≤ |x s| := by linarith only [fl]
    have hL : 0 < 2*(d+j) := by positivity
    have dl := chord s (hd.trans (low s hs))
    have eg := simple s (d+1) (2*(d+j)) (by positivity) (by linarith only [sz,one])
      hL (by linarith only [sz,dl])
    simpa only [cap,if_neg hj,c,mul_pow] using (eg.trans_eq (by dsimp [c]; rw [mul_pow,← div_div]; norm_num :
      (1.009+0.01647*(4*p+4/(d+1)))/(2*(d+j))^4 = c/(d+j)^4))
  apply (Finset.sum_le_sum env).trans
  apply shiftedRows U hU d low cap (fun j => by dsimp [cap]; split_ifs <;> positivity)
  intro N
  cases N with
  | zero => simp; positivity
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [cap,Nat.succ_ne_zero,if_false,if_pos]
    have sums : (∑ j ∈ Finset.range N, 1/(d+(j+1:ℕ))^4) ≤
        1/(d+1)^4+1/(3*(d+1)^3) := by
      cases N with
      | zero => simp; positivity
      | succ N =>
        rw [Finset.sum_range_succ']
        push_cast
        have h := tail (d+1) (by positivity) N
        have he (j : ℕ) : d+(j+1+1:ℝ) = d+1+j+1 := by ring
        simp only [he]
        linarith only [h,show 0 ≤ 1/(3*(d+1+N)^3) by positivity]
    have h := mul_le_mul_of_nonneg_left sums cp
    rw [Finset.mul_sum] at h
    simp only [mul_one_div] at h
    change _ ≤ K+c*_
    linarith only [h]

end AetherAway
end

open MeasureTheory

namespace SuperResolution

theorem scaledStrict (fc : ℕ) (hfc : 128 ≤ fc) (hev : Even fc)
    (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1)
    (hsep : ENNReal.ofReal (1 / ((fc:ℝ)/2+1)) ≤ minSep (circlePts T))
    (v : ℝ → ℂ) (hv : ∀ t ∈ T, ‖v t‖ = 1) (α β : ℝ → ℂ) (hαβ : IsInterpCoeff fc T v α β)
    (τ : ℝ) (hτ : τ ∈ T) :
    ∀ t : ℝ, (t : UnitAddCircle) ∉ circlePts T → ‖dualPoly fc T α β t‖ < 1 := by
  classical
  have sep_at {x y : UnitAddCircle} (hx : x ∈ circlePts T) (hy : y ∈ circlePts T)
      (hne : x ≠ y) : minSep (circlePts T) ≤ ENNReal.ofReal (dist x y) :=
    iInf_le_of_le x (iInf_le_of_le hx (iInf_le_of_le y (iInf_le_of_le hy (iInf_le _ hne))))
  have hm : (τ : UnitAddCircle) ∈ circlePts T := Finset.mem_image_of_mem _ hτ
  have hf : (0 : ℝ) < fc := by exact_mod_cast (show 0 < fc by omega)
  have off {t : ℝ} (lo : 0.1649 / fc ≤ dist (t : UnitAddCircle) (τ : UnitAddCircle))
      (hi : ENNReal.ofReal (2 * dist (t : UnitAddCircle) (τ : UnitAddCircle)) ≤ minSep (circlePts T)) :
      (t : UnitAddCircle) ∉ circlePts T := by
    intro ht
    have pos : 0 < dist (t : UnitAddCircle) (τ : UnitAddCircle) := lt_of_lt_of_le (by positivity) lo
    have bound := hi.trans (sep_at ht hm (dist_pos.mp pos))
    have := (ENNReal.ofReal_le_ofReal_iff pos.le).mp bound
    linarith
  have mid {s : ℝ} (hs : 0 < s) : s ∈ Set.Ioo 0 (2*s) := ⟨hs, by linarith⟩
  have ke : (fun s : ℝ => kernel fc (-s)) = kernel fc := by
    funext s
    simp [kernel, mul_neg, Real.sin_neg]
  obtain ⟨n, hn⟩ := hev
  ·
    suffices outer : ∀ t : ℝ, (∀ s ∈ T,
        0.1649 / fc < dist (t : UnitAddCircle) (s : UnitAddCircle)) →
        ‖dualPoly fc T α β t‖ < 1 by
      have strict (t : ℝ) (ht : (t : UnitAddCircle) ∉ circlePts T) :
          ‖dualPoly fc T α β t‖ < 1 := by
        by_cases far : ∀ s ∈ T, 0.1649 / fc < dist (t : UnitAddCircle) (s : UnitAddCircle)
        · exact outer t far
        push_neg at far
        obtain ⟨s, hs, hd⟩ := far
        apply AetherAway.closeBound fc hfc ⟨n,hn⟩ T hT hsep v hv α β hαβ s hs t _ hd
        apply dist_pos.mpr
        intro he
        exact ht (he ▸ Finset.mem_image_of_mem _ hs)
      exact strict
    intro t ht
    have coeff := SuperResolution.aetherAnyCoefficients fc hfc ⟨n,hn⟩ T hT hsep v hv α β hαβ
    let m : ℝ := (fc:ℝ)/2+1
    have mm : 0 < m := by dsimp [m]; positivity
    let centered (x : ℝ) := x - (round x : ℤ)
    have circle_dist_eq_centered (i j : ℝ) :
        dist (i : UnitAddCircle) (j : UnitAddCircle) = |centered (i-j)| := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
      simp [centered]

    have centered_separation (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1)
        (δ : ℝ) (hs : ENNReal.ofReal δ ≤ minSep (circlePts T))
        (t i j : ℝ) (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
        δ ≤ |centered (i-t) - centered (j-t)| := by
      have ni : (i : UnitAddCircle) ≠ (j : UnitAddCircle) := by
        apply fun he => hne ?_
        apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0) _ _).mp he
        · simpa using hT i hi
        · simpa using hT j hj
      have ci : (i : UnitAddCircle) ∈ circlePts T := Finset.mem_image.mpr ⟨i,hi,rfl⟩
      have cj : (j : UnitAddCircle) ∈ circlePts T := Finset.mem_image.mpr ⟨j,hj,rfl⟩
      have e : minSep (circlePts T) ≤ ENNReal.ofReal (dist (i : UnitAddCircle) (j : UnitAddCircle)) :=
        iInf_le_of_le (i : UnitAddCircle) (iInf_le_of_le ci (iInf_le_of_le (j : UnitAddCircle)
          (iInf_le_of_le cj (iInf_le _ ni))))
      have lower := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hs.trans e)
      rw [circle_dist_eq_centered] at lower
      apply lower.trans
      have h := round_le (i-j) (round (i-t)-round (j-t))
      simp only [Int.cast_sub] at h
      convert h using 1 <;> unfold centered <;> congr 1 <;> ring
    let x := fun s : ℝ => m*centered (s-t)
    have sepX (i : ℝ) (hi : i ∈ T) (j : ℝ) (hj : j ∈ T) (hne : i ≠ j) :
        1 ≤ |x i-x j| := by
      have h := centered_separation T hT _ hsep t i j hi hj hne
      have msep : 1 ≤ m*(1/m) := by rw [mul_one_div_cancel mm.ne']
      exact msep.trans (by simpa [x, ← mul_sub, abs_mul, abs_of_pos mm] using
        mul_le_mul_of_nonneg_left h mm.le)
    have shiftedRows := AetherAway.shiftedRowsAux T x sepX
    have mm65 : 65 ≤ m := by dsimp [m]; linarith only [show (128:ℝ) ≤ fc by exact_mod_cast hfc]
    let H (x : ℝ) := kernel fc (m⁻¹*x)
    let A (y : ℝ) := Real.sin (Real.pi*y)^4
    let F (y : ℝ) := m*Real.sin ((Real.pi/m)*y)
    let G (y : ℝ) := Real.pi*Real.cos ((Real.pi/m)*y)
    let B (y : ℝ) := 1/F y^4
    have Fder (x : ℝ) : HasDerivAt F (G x) x := by
      have line : HasDerivAt (fun y : ℝ => (Real.pi/m)*y) (Real.pi/m) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.pi/m)
      exact (show G x = m*(Real.cos (Real.pi/m*x)*(Real.pi/m)) by dsimp [G]; field_simp <;> ring) ▸ line.sin.const_mul m
    have Hprod {x : ℝ} (hx : F x ≠ 0) : H =ᶠ[nhds x] A*B := by
      filter_upwards [(Fder x).continuousAt.eventually_ne hx] with y hy
      have ns : Real.sin (Real.pi * (m⁻¹*y)) ≠ 0 := by
        intro h
        apply hy
        simp [F, show Real.pi/m*y = Real.pi*(m⁻¹*y) by ring, h]
      simp only [H,kernel,ns,if_false,Pi.mul_apply,A,B,F]
      change (Real.sin (m*Real.pi*(m⁻¹*y))/(m*Real.sin (Real.pi*(m⁻¹*y))))^4 = _
      rw [show m*Real.pi*(m⁻¹*y) = Real.pi*y by field_simp,
        show Real.pi*(m⁻¹*y) = Real.pi/m*y by ring, div_pow]
      ring
    let p : ℝ := 22/7
    let W (s : ℝ) := 1.009*|H (abs (x s))| + 0.01647*|deriv H (abs (x s))|
    have weighted : ‖dualPoly fc T α β t‖ ≤ ∑ s ∈ T, W s := by
      unfold dualPoly
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro s hs
      have cc := coeff s hs
      have ca : ‖α s‖ ≤ 1.009 := by
        have hh := norm_sub_le (α s-v s) (-v s)
        rw [sub_neg_eq_add,sub_add_cancel,norm_neg,hv s hs] at hh
        linarith only [hh,cc.1]
      have cb : m * ‖β s‖ ≤ 0.01647 := cc.2
      have per := AetherNearSpike.periodicKernel fc ⟨n,hn⟩
      have dp : Function.Periodic (deriv (kernel fc)) 1 := by
        intro y
        rw [← deriv_comp_add_const]
        exact congrArg (fun f : ℝ → ℝ => deriv f y) (funext per)
      have oddD (y : ℝ) : deriv (kernel fc) (-y) = -deriv (kernel fc) y := by
        have h := deriv_comp_neg (kernel fc) y
        rw [ke] at h
        linarith only [h]
      have liftAbs (f : ℝ → ℝ) (period : Function.Periodic f 1)
          (sym : ∀ y, |f (-y)| = |f y|) :
          |f (t-s)| = |f (m⁻¹*abs (x s))| := by
        have he : f (centered (s-t)) = f (s-t) := by
          simpa [centered] using period.sub_int_mul_eq (x := s-t) (round (s-t))
        rw [← neg_sub s t, sym, ← he]
        simp only [x, abs_mul, abs_of_pos mm, inv_mul_cancel_left₀ mm.ne']
        rcases le_total 0 (centered (s-t)) with h|h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h,sym]
      have a := liftAbs _ per (fun y => congrArg abs (congrFun ke y))
      have b := liftAbs _ dp (fun y => by rw [oddD,abs_neg])
      have dr := deriv_comp_mul_left m⁻¹ (kernel fc) (abs (x s))
      change deriv H (abs (x s)) = m⁻¹*deriv (kernel fc) (m⁻¹*abs (x s)) at dr
      have scale : |deriv (kernel fc) (t-s)| = m * |deriv H (abs (x s))| := by
        rw [dr,abs_mul,abs_inv,abs_of_pos mm,b,mul_inv_cancel_left₀ mm.ne']
      apply (norm_add_le _ _).trans
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,a,scale,W,H]
      rw [← mul_assoc, mul_comm (‖β s‖) m]
      exact add_le_add (mul_le_mul_of_nonneg_right ca (abs_nonneg _))
        (mul_le_mul_of_nonneg_right cb (abs_nonneg _))
    have rangeX (s : ℝ) : |x s| ≤ m/2 := by
      rw [show |x s| = m*|centered (s-t)| by simp [x,abs_mul,abs_of_pos mm]]
      dsimp [centered]
      linarith only [mul_le_mul_of_nonneg_left (abs_sub_round (s-t)) mm.le]
    have termBound (s X L S C : ℝ) (hX : 0 < X) (hx : X ≤ |x s|)
        (hL : 0 < L) (hl : L ≤ F (abs (x s)))
        (hs : |Real.sin (Real.pi*abs (x s))| ≤ S)
        (hc : |Real.cos (Real.pi*abs (x s))| ≤ C) :
        W s ≤ (1.009*S^4+0.01647*(4*p*S^3*C+4*S^4/X))/L^4 := by
      have b := AetherAway.envelopeAux m H mm Fder @Hprod hX hx (rangeX s) hL hl hs hc
      calc W s ≤ 1.009*(S^4/L^4)+0.01647*((4*p*S^3*C+4*S^4/X)/L^4) :=
             add_le_add (mul_le_mul_of_nonneg_left b.1 (by norm_num))
               (mul_le_mul_of_nonneg_left b.2 (by norm_num))
           _ = _ := by ring
    have simple (s X L : ℝ) (hX : 0 < X) (hx : X ≤ |x s|)
        (hL : 0 < L) (hl : L ≤ F (abs (x s))) :
        W s ≤ (1.009+0.01647*(4*p+4/X))/L^4 := by
      simpa using termBound s X L 1 1 hX hx hL hl (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    have chord (s : ℝ) (hx : 0.01 ≤ |x s|) : 2*|x s| ≤ F (abs (x s)) := by
      simpa only [F,div_mul_eq_mul_div] using
        (AetherAway.den_lower m (abs (x s)) 0.01 mm65 (by norm_num) (by norm_num) hx (rangeX s)).2
    have rowBudget := AetherAway.rowBudgetAux T x W F sepX simple chord
    have peel (U : Finset ℝ) (hU : U ⊆ T) (d K : ℝ) (hk : 0 ≤ K)
        (low : ∀ s ∈ U, d ≤ |x s|) (first : ∀ s ∈ U, |x s| < d+1 → W s ≤ K) :
        ∑ s ∈ U, W s ≤ 2*K+∑ s ∈ U.filter (fun s => ¬ |x s| < d+1), W s := by
      let V := U.filter fun s => |x s| < d+1
      let cap (j : ℕ) := if j=0 then K else 0
      have cN (N : ℕ) : ∑ j ∈ Finset.range N, cap j ≤ K := by
        cases N with
        | zero => simpa using hk
        | succ N => simp [cap]
      have hh := shiftedRows V ((Finset.filter_subset _ _).trans hU) d
        (fun s hs => low s (Finset.mem_filter.mp hs).1) cap (by intro j; simp [cap]; split_ifs <;> positivity) K cN
      have vv : ∑ s ∈ V, W s ≤ 2*K := by
        apply (Finset.sum_le_sum ?_).trans hh
        intro s hs
        have hh := Finset.mem_filter.mp hs
        have z : ⌊|x s|-d⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith only [hh.2])
        simpa [z,cap] using first s hh.1 hh.2
      rw [← Finset.sum_filter_add_sum_filter_not U (fun s => |x s| < d+1) W]
      exact add_le_add vv (le_refl _)
    have denFirst (s d : ℝ) (hd : 0 < d) (hu : d ≤ 4) (hs : d ≤ |x s|) :
        3.1*d ≤ F (abs (x s)) := by
      let u := Real.pi*d/m
      have du : 0 < u := by dsimp [u]; positivity
      have um : u*m = Real.pi*d := div_mul_cancel₀ _ mm.ne'
      have ub : u ≤ 1/4 := (div_le_iff₀ mm).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left hu Real.pi_pos.le,Real.pi_lt_four,mm65])
      have cub := Real.sin_gt_sub_cube du
      have u3 : u^3 ≤ (1/4 : ℝ)^2*u := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ du.le ub 2) du.le
      have lc : 0.989*u ≤ Real.sin u := by linarith only [cub,u3,du]
      have xt : Real.pi*abs (x s)/m ≤ Real.pi/2 := (div_le_iff₀ mm).mpr
        (by linarith only [mul_le_mul_of_nonneg_left (rangeX s) Real.pi_pos.le])
      have mono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [du,Real.pi_pos] : -(Real.pi/2) ≤ u)
        xt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs Real.pi_pos.le) mm.le)
      dsimp [F]
      rw [div_mul_eq_mul_div]
      nlinarith only [mul_le_mul_of_nonneg_right (lc.trans mono) mm.le,um,
        mul_le_mul_of_nonneg_right Real.pi_gt_d4.le hd.le,hd]
    let major (d : ℝ) := (1.009+0.01647*(4*p+4/d))/(3.1*d)^4
    have broad (s d : ℝ) (hd : 0 < d) (hu : d ≤ 4) (hs : d ≤ |x s|) :
        W s ≤ major d := simple _ _ _ hd hs (by positivity) (denFirst _ _ hd hu hs)
    let tailSum (d : ℝ) := (1.009+0.01647*(4*p+4/(d+3)))/16*
      (1/(d+3)^4+1/(3*(d+3)^3))
    have remoteSum (U : Finset ℝ) (hU : U ⊆ T) (d K : ℝ) (hd : 0.5 ≤ d) (hu : d ≤ 1)
        (hk : 0 ≤ K) (low : ∀ s ∈ U, d ≤ |x s|) (first : ∀ s ∈ U, W s ≤ K) :
        ∑ s ∈ U, W s ≤ 2*(K+major (d+1)+major (d+2)+tailSum d) := by
      let V := U.filter fun s => ¬ |x s| < d+1
      let Z := V.filter fun s => ¬ |x s| < (d+1)+1
      have vsub : V ⊆ T := (Finset.filter_subset _ _).trans hU
      have zsub : Z ⊆ T := (Finset.filter_subset _ _).trans vsub
      have vl (s : ℝ) (hs : s ∈ V) : d+1 ≤ |x s| := le_of_not_gt (Finset.mem_filter.mp hs).2
      have zl (s : ℝ) (hs : s ∈ Z) : d+2 ≤ |x s| := by
        linarith only [le_of_not_gt (Finset.mem_filter.mp hs).2]
      have dp : 0 < d := by linarith only [hd]
      have v := peel U hU d K hk low (fun s hs _ => first s hs)
      have z := peel V vsub (d+1) (major (d+1)) (by dsimp [major,p]; positivity) vl
        (fun s hs _ => broad s _ (by positivity) (by linarith only [hu]) (vl s hs))
      have w := rowBudget Z zsub (d+2) (major (d+2)) (by linarith only [hd])
        (by dsimp [major,p]; positivity) zl
        (fun s hs => broad s _ (by positivity) (by linarith only [hu]) (zl s hs))
      change _ ≤ 2*K+∑ s ∈ V, W s at v
      change _ ≤ 2*major (d+1)+∑ s ∈ Z, W s at z
      rw [show d+2+1 = d+3 by ring] at w
      dsimp only [tailSum]
      linarith only [v,z,w]
    let side (d : ℝ) := (1.009*0.708^4+0.01647*(4*p*0.708^3+4*0.708^4/d))/(3.1*d)^4
    have sideBound (s : ℝ) (d : ℝ) (hd : 0.75 ≤ d) (hu : d ≤ 1) (hx : d ≤ |x s|) :
        W s ≤ max (side d) (major 1.25) := by
      by_cases h : 1.25 ≤ |x s|
      · exact (broad _ _ (by norm_num) (by norm_num) h).trans (le_max_right _ _)
      have angle : |Real.pi*abs (x s)-Real.pi| ≤ Real.pi/4 := by
        apply abs_le.mpr
        constructor <;> linarith only [mul_le_mul_of_nonneg_left (hd.trans hx) Real.pi_pos.le,
          mul_le_mul_of_nonneg_left (le_of_not_ge h) Real.pi_pos.le]
      have sb := AetherAway.window _ angle
      have dp : 0 < d := by linarith only [hd]
      apply le_trans _ (le_max_left _ _)
      simpa [side] using termBound s d (3.1*d) 0.708 1 dp hx (by positivity)
        (denFirst s d dp (by linarith only [hu]) hx) sb (Real.abs_cos_le_one _)
    obtain ⟨i,hi,least⟩ := Finset.exists_min_image T (fun s => abs (x s)) ⟨τ,hτ⟩
    by_cases far : 0.45 ≤ |x i|
    · have low (s : ℝ) (hs : s ∈ T) := far.trans (least s hs)
      exact weighted.trans_lt ((rowBudget T (fun _ h => h) 0.45 (major 0.45)
        (by norm_num) (by dsimp [major,p]; positivity) low
        (fun s hs => broad s _ (by norm_num) (by norm_num) (low s hs))).trans_lt (by norm_num [major,p]))
    have remote (s : ℝ) (hs : s ∈ T.erase i) : 1 - |x i| ≤ |x s| := by
      have b := sepX s (Finset.mem_of_mem_erase hs) i hi (Finset.ne_of_mem_erase hs)
      linarith only [b,abs_sub (x s) (x i)]
    let u := abs (x i)
    have upos : 0.08245 ≤ u := by
      have h := ht i hi
      rw [dist_comm,circle_dist_eq_centered] at h
      have eq : u = m*abs (centered (i-t)) := by simp [u,x,abs_mul,abs_of_pos mm]
      rw [eq]
      have hd := (div_lt_iff₀ hf).mp h
      dsimp only [m]
      linarith only [hd,abs_nonneg (centered (i-t))]
    have um : u ≤ m/2 := rangeX i
    have mid : m = (n:ℝ)+1 := by dsimp [m]; rw [hn]; push_cast; ring
    have ht0 : 0 < m⁻¹*u := by apply mul_pos (inv_pos.mpr mm); linarith only [upos]
    have ht1 : |m⁻¹*u| < 1 := by
      rw [abs_of_pos ht0,inv_mul_eq_div]
      exact (div_lt_one mm).mpr (by linarith only [um,mm])
    have sl : |deriv H u| ≤ 13.2*u := by
      have b := AetherAway.center_slope hn ht1
      change |deriv (kernel fc) (m⁻¹*u)| ≤ 13.2*((n:ℝ)+1)^2*abs (m⁻¹*u) at b
      rw [← mid,abs_of_pos ht0] at b
      change |deriv (fun y => kernel fc (m⁻¹*y)) u| ≤ _
      rw [deriv_comp_mul_left,smul_eq_mul,abs_mul,abs_inv,abs_of_pos mm]
      apply (mul_le_mul_of_nonneg_left b (inv_nonneg.mpr mm.le)).trans_eq
      field_simp
    have peak (l h a k : ℝ) (hl : l ≤ u) (hh : u ≤ h) (hhalf : h ≤ 1/2)
        (ha : 0 ≤ a) (a2 : a*h^2 ≤ 1) (hcoef : a+0.0004+0.82*h^2 ≤ 1.6447)
        (hk : k ≤ 4*a-6*a^2*h^2) (kp : 0 ≤ k) (decr : 0.01647*13.2 ≤ 1.009*k*(2*l)) :
        W i ≤ 1.009*(1-k*l^2)+0.01647*13.2*l := by
      have pu : 0 < u := by linarith only [upos]
      have dp := AetherAway.polynomial_drop mm65 pu hh hhalf ha a2 hcoef hk
      have nozero : F u ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 3.1*u)
        (denFirst i u pu (by linarith only [hh,hhalf]) le_rfl)).ne'
      have eq := (Hprod nozero).eq_of_nhds
      have hval : |H u| ≤ 1-k*u^2 := by
        rw [eq,Pi.mul_apply]
        rw [abs_of_nonneg (show 0 ≤ A u*B u by dsimp [A,B]; positivity)]
        dsimp only [A,B,F]
        rw [← div_eq_mul_one_div, div_mul_eq_mul_div, ← div_pow]
        exact dp
      change 1.009*|H u| + 0.01647*|deriv H u| ≤ _
      apply (add_le_add (mul_le_mul_of_nonneg_left hval (by norm_num))
        (mul_le_mul_of_nonneg_left sl (by norm_num))).trans
      have dd : 0 ≤ 1.009*k*(u+l)-0.01647*13.2 := by
        nlinarith only [decr,mul_nonneg kp (sub_nonneg.mpr hl)]
      nlinarith only [mul_nonneg dd (sub_nonneg.mpr hl)]
    have finish (h K P : ℝ) (hh : u ≤ h) (dh : 0.5 ≤ 1-h) (hu : 1-h ≤ 1)
        (hk : 0 ≤ K) (center : W i ≤ P)
        (first : ∀ s, 1-h ≤ |x s| → W s ≤ K)
        (budget : P+2*(K+major (1-h+1)+major (1-h+2)+tailSum (1-h)) < 1) :
        ‖dualPoly fc T α β t‖ < 1 := by
      have low (s : ℝ) (hs : s ∈ T.erase i) : 1-h ≤ |x s| := by
        have b := remote s hs
        change 1-u ≤ _ at b
        linarith only [hh,b]
      have rr := remoteSum (T.erase i) (Finset.erase_subset _ _) (1-h) K dh hu hk low
        (fun s hs => first s (low s hs))
      rw [← Finset.sum_erase_add _ W hi] at weighted
      linarith only [weighted,rr,center,budget]
    exact AetherAway.casesAux u (W i) W x _ upos far peak finish sideBound broad

end SuperResolution

open MeasureTheory
namespace SuperResolution
theorem scaledCoefficients (fc : ℕ) (hfc : 128 ≤ fc) (hev : Even fc)
    (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1)
    (hsep : ENNReal.ofReal (1 / ((fc:ℝ)/2+1)) ≤ minSep (circlePts T))
    (v : ℝ → ℂ) (hv : ∀ t ∈ T, ‖v t‖ = 1) :
    ∃ α β : ℝ → ℂ, IsInterpCoeff fc T v α β ∧
      (∀ t ∈ T, ‖α t‖ ≤ 1 + 8.824e-3) ∧ (∀ t ∈ T, ‖β t‖ ≤ 3.294e-2 / fc) ∧
      (∀ τ ∈ T, v τ = 1 → 1 - 8.824e-3 ≤ (α τ).re ∧ |(α τ).im| ≤ 8.824e-3) := by
  classical
  let S : List ℕ := [0,196,383,556,708,832,924,981,1000,981,924,832,708,556,383,196,0]
  let C : List ℕ := [1000,981,924,832,708,556,383,196,0,196,383,556,708,832,924,981,1000]
  let caps : List (ℕ × ℕ × ℕ) := [(2806,29537,379545),(316,2566,26367),(78,576,5344),(28,194,1709)]
  suffices bin_budget : ∀ (j : Fin 4) (i : Fin 16),
      let X : ℚ := j.val + 1 + (i.val : ℚ)/16
      let s : ℚ := (max (S.getD i.val 0) (S.getD (i.val+1) 0) : ℕ)/1000
      let c : ℚ := (max (C.getD i.val 0) (C.getD (i.val+1) 0) : ℕ)/1000
      let a := s^4
      let p : ℚ := 22/7
      let d := 4*p*s^3*c
      let e := 4*p^2*max (3*s^2*c^2) a
      let B := (31/10*X)^4
      let r := caps.getD j.val (0,0,0)
      a/B ≤ (r.1 : ℚ)/1000000 ∧ (d+4*a/X)/B ≤ (r.2.1 : ℚ)/1000000 ∧
      (e+8*d/X+(20/X^2+4*p^2/65^2)*a)/B ≤ (r.2.2 : ℚ)/1000000 by
    have ke : (fun s : ℝ => kernel fc (-s)) = kernel fc := by
      funext s
      simp [kernel, mul_neg, Real.sin_neg]
    have kd : deriv (kernel fc) 0 = 0 := by
      have hd := deriv_comp_neg (kernel fc) (0 : ℝ)
      rw [ke, neg_zero] at hd
      linarith only [hd]
    obtain ⟨n, hn⟩ := hev
    have hf : (fc : ℝ) / 2 = (n : ℝ) := by rw [hn]; push_cast; ring
    let P : Polynomial ℝ := (Polynomial.Chebyshev.U ℝ (n : ℤ) *
      Polynomial.C (((n : ℝ) + 1)⁻¹)) ^ 4
    have hm : (n : ℝ) + 1 ≠ 0 := by positivity
    have represent : kernel fc = fun t => P.eval (Real.cos (Real.pi * t)) := by
      clear * - hf hm
      funext t
      simp only [P, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, kernel, hf]
      split_ifs with hs
      · have hc := Real.sin_sq_add_cos_sq (Real.pi * t)
        rw [hs] at hc
        rcases (sq_eq_one_iff).mp (by linarith only [hc] : Real.cos (Real.pi * t) ^ 2 = 1) with e | e
        · simp [e, Polynomial.Chebyshev.U_eval_one, hm]
        · rw [e, Polynomial.Chebyshev.U_eval_neg_one]
          rcases Int.units_eq_one_or ((n : ℤ).negOnePow) with h | h <;> simp [h, hm] <;> field_simp <;> ring
      · congr 1
        have hu := Polynomial.Chebyshev.U_real_cos (Real.pi * t) (n : ℤ)
        push_cast at hu
        rw [mul_assoc, ← hu]
        field_simp
    have angle (t : ℝ) : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have slope : deriv (kernel fc) = fun t =>
        P.derivative.eval (Real.cos (Real.pi * t)) * (-Real.sin (Real.pi * t) * Real.pi) := by
      rw [represent]
      funext t
      exact ((P.hasDerivAt _).comp t ((angle t).cos)).deriv
    have curvature : deriv (deriv (kernel fc)) 0 =
        -(Real.pi ^ 2 / 3) * fc * (fc + 4) := by
      clear * - slope angle hn hm
      rw [slope]
      have hh := (((P.derivative.hasDerivAt _).comp 0 ((angle 0).cos)).mul
        (((angle 0).sin.neg).mul_const Real.pi)).deriv
      refine hh.trans ?_
      simp [Function.comp_apply, P, Polynomial.derivative_pow, Polynomial.derivative_mul,
        Polynomial.Chebyshev.derivative_U_eval_one_eq_div, Polynomial.Chebyshev.U_eval_one, hn]
      field_simp
      ring
    let m : ℝ := (fc : ℝ)/2+1
    have mm65 : 65 ≤ m := by dsimp [m]; linarith only [show (128:ℝ) ≤ fc by exact_mod_cast hfc]
    have mm : 0 < m := by linarith only [mm65]
    let jet (k : ℕ) (y : ℝ) :=
      if k=0 then kernel fc y else if k=1 then m⁻¹ * deriv (kernel fc) y
      else m⁻¹^2 * deriv (deriv (kernel fc)) y
    have scaled_bounds {a b : ℝ} (ha : a ≤ 1 + 0.0073 * a + 0.077 * b)
        (hb : 12 * b ≤ 0.077 * a) :
        0.0073 * a + 0.077 * b ≤ 8.824e-3 ∧ 2 * b ≤ 3.294e-2 := by
      clear * - ha hb
      constructor <;> linarith
    let E := ↥T → ℂ
    have block_solve (L : (E × E) →ₗ[ℂ] (E × E))
        (h₀ : ∀ z, ‖z.1 - (L z).1‖ ≤ 0.0073 * ‖z.1‖ + 0.077 * ‖z.2‖)
        (h₁ : ∀ z, (L z).2 = 0 → 12 * ‖z.2‖ ≤ 0.077 * ‖z.1‖)
        (w : E) (hw : ‖w‖ ≤ 1) :
        ∃ z, L z = (w, 0) ∧ ‖z.1 - w‖ ≤ 8.824e-3 ∧ 2 * ‖z.2‖ ≤ 3.294e-2 := by
      clear * - h₀ h₁ w hw scaled_bounds
      have nullvec (z) (hz : L z = 0) : z = 0 := by
        have h := h₀ z
        rw [hz] at h
        simp at h
        have k := h₁ z (by rw [hz]; rfl)
        exact Prod.ext (norm_eq_zero.mp (by linarith only [h,k,norm_nonneg z.1,norm_nonneg z.2]))
          (norm_eq_zero.mp (by linarith only [h,k,norm_nonneg z.1,norm_nonneg z.2]))
      have inj : Function.Injective L := fun x y he =>
        sub_eq_zero.mp (nullvec (x - y) (by rw [map_sub, he, sub_self]))
      obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp inj) (w, 0)
      have h := h₀ z
      rw [hz] at h
      change ‖z.1 - w‖ ≤ _ at h
      have k := h₁ z (by rw [hz])
      have tr := norm_add_le (z.1 - w) w
      rw [sub_add_cancel] at tr
      obtain ⟨ha, hb⟩ := scaled_bounds (by linarith only [tr,h,hw] : ‖z.1‖ ≤ 1 + 0.0073 * ‖z.1‖ +
        0.077 * ‖z.2‖) k
      exact ⟨z, hz, h.trans ha, hb⟩
    let ext (z : E) (s : ℝ) := if h : s ∈ T then z ⟨s,h⟩ else 0
    let D (k : ℕ) : E →ₗ[ℂ] E := {
      toFun := fun z t => ∑ s ∈ T, ext z s * (jet k (t.val-s) : ℂ)
      map_add' := by
        intro a b
        funext t
        change _ = (∑ s ∈ T, ext a s * (jet k (t.val-s) : ℂ)) + ∑ s ∈ T, ext b s * (jet k (t.val-s) : ℂ)
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        simp [ext,E,hi,add_mul]
      map_smul' := by
        intro c a
        funext t
        change _ = c * ∑ s ∈ T, ext a s * (jet k (t.val-s) : ℂ)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp [ext,E,hi,mul_assoc] }
    let R (k : ℕ) := if k=0 then (0.0073:ℝ) else if k=1 then 0.077 else 0.92
    have residual (k : ℕ) (row : ∀ t ∈ T, ∑ s ∈ T.erase t, |jet k (t-s)| ≤ R k)
        (z : E) : ‖D k z - (jet k 0 : ℂ) • z‖ ≤ R k * ‖z‖ := by
      clear * - row
      have hr : 0 ≤ R k := by dsimp [R]; split_ifs <;> norm_num
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hr (norm_nonneg _))).mpr
      intro t
      change ‖(∑ s ∈ T, ext z s * (jet k (t.val-s) : ℂ)) - (jet k 0 : ℂ)*z t‖ ≤ _
      rw [← Finset.sum_erase_add _ _ t.property]
      simp only [sub_self,ext,dif_pos t.property]
      rw [mul_comm (z t),add_sub_cancel_right]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ s ∈ T.erase t.val, |jet k (t.val-s)| * ‖z‖ := by
          apply Finset.sum_le_sum
          intro s hs
          simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
            dif_pos (Finset.mem_of_mem_erase hs)]
          rw [mul_comm]
          gcongr
          exact norm_le_pi_norm z _
        _ = _ * ‖z‖ := (Finset.sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (row t t.property) (norm_nonneg _)
    let L := ((D 0).comp (LinearMap.fst ℂ E E) + (D 1).comp (LinearMap.snd ℂ E E)).prod
      ((D 1).comp (LinearMap.fst ℂ E E) + (D 2).comp (LinearMap.snd ℂ E E))
    have diagonal : 12.92 ≤ |jet 2 0| := by
      clear * - curvature mm65 mm
      have ef : (fc:ℝ) = 2*(m-1) := by dsimp [m]; ring
      have p2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) Real.pi_gt_d2.le 2
      have m2 : 65^2 ≤ m^2 := by gcongr
      have ms := mul_le_mul_of_nonneg_left p2 (show 0 ≤ m^2-1 by linarith only [m2])
      simp only [jet,if_neg (by decide : ¬2=0),if_neg (by decide : ¬2=1),curvature]
      refine le_trans ?_ (neg_le_abs _)
      rw [ef]
      field_simp
      linarith only [ms,m2]
    have from_rows (row : ∀ k t, t ∈ T → ∑ s ∈ T.erase t, |jet k (t-s)| ≤ R k) :
        ∃ z : E × E, L z = ((fun i : ↥T => v i.val),0) ∧
          ‖z.1 - fun i : ↥T => v i.val‖ ≤ 8.824e-3 ∧ 2*‖z.2‖ ≤ 3.294e-2 := by
      clear * - residual diagonal block_solve row kd hv
      have d0 (a : E) : ‖D 0 a - a‖ ≤ 0.0073*‖a‖ := by
        simpa [jet,R,kernel] using residual 0 (row 0) a
      have d1 (a : E) : ‖D 1 a‖ ≤ 0.077*‖a‖ := by
        simpa [jet,R,kd] using residual 1 (row 1) a
      apply block_solve L
      · intro z
        change ‖z.1-(D 0 z.1 + D 1 z.2)‖ ≤ _
        rw [← sub_sub]
        exact (norm_sub_le ..).trans (add_le_add ((norm_sub_rev ..).le.trans (d0 _)) (d1 _))
      · intro z hz
        change D 1 z.1 + D 2 z.2 = 0 at hz
        have h2 := residual 2 (row 2) z.2
        change _ ≤ 0.92*‖z.2‖ at h2
        have tri := norm_sub_le (D 2 z.2) (D 2 z.2 - (jet 2 0 : ℂ) • z.2)
        rw [sub_sub_cancel,norm_smul,Complex.norm_real,Real.norm_eq_abs] at tri
        have ne : D 2 z.2 = -(D 1 z.1) := by linear_combination hz
        rw [ne,norm_neg] at tri
        rw [ne] at h2
        linarith only [tri,h2,d1 z.1,mul_le_mul_of_nonneg_right diagonal (norm_nonneg z.2)]
      · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun t => (hv t t.property).le
    suffices row : ∀ k t, t ∈ T → ∑ s ∈ T.erase t, |jet k (t-s)| ≤ R k by
      obtain ⟨z, hz, ha,hb⟩ := from_rows row
      let α := ext z.1
      let β := fun s => (m⁻¹:ℂ)*ext z.2 s
      refine ⟨α,β,?_,?_,?_,?_⟩
      · intro t ht
        let i : ↥T := ⟨t,ht⟩
        have eq0 := congrArg (fun a : E × E => a.1 i) hz
        have eq1 := congrArg (fun a : E × E => a.2 i) hz
        change D 0 z.1 i + D 1 z.2 i = v t at eq0
        change D 1 z.1 i + D 2 z.2 i = 0 at eq1
        constructor
        · refine Eq.trans ?_ eq0
          change (∑ s ∈ T, _) = (∑ s ∈ T, _) + ∑ s ∈ T, _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro s hs
          simp [jet,α,β,i]
          <;> ring
        · have nz : (m:ℂ) ≠ 0 := by exact_mod_cast mm.ne'
          apply (mul_right_injective₀ (a := (m:ℂ)⁻¹) (inv_ne_zero nz))
          change (m:ℂ)⁻¹ * _ = (m:ℂ)⁻¹ * 0
          rw [mul_zero]
          refine Eq.trans ?_ eq1
          change (m:ℂ)⁻¹*(∑ s ∈ T, _) = (∑ s ∈ T, _) + ∑ s ∈ T, _
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro s hs
          simp [jet,α,β,i]
          <;> ring
      · intro t ht
        let i : ↥T := ⟨t,ht⟩
        have hi := (norm_le_pi_norm (z.1 - fun i : ↥T => v i.val) i).trans ha
        have tr := norm_add_le (z.1 i-v t) (v t)
        rw [sub_add_cancel,hv t ht] at tr
        change ‖z.1 i - v t‖ ≤ _ at hi
        simpa [α,ext,ht,i] using (show ‖z.1 i‖ ≤ 1+8.824e-3 by linarith only [tr,hi])
      · intro t ht
        have ff : 0 < (fc:ℝ) := by exact_mod_cast (show 0 < fc by omega)
        have h := norm_le_pi_norm z.2 (⟨t,ht⟩ : ↥T)
        simp only [β,ext,dif_pos ht,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mm]
        rw [← div_eq_inv_mul]
        apply (div_le_div_iff₀ mm ff).mpr
        linarith only [ff,mul_le_mul_of_nonneg_right (show 2*‖z.2 ⟨t,ht⟩‖ ≤ 3.294e-2 by linarith only [h,hb]) ff.le,
          show m = (fc:ℝ)/2+1 from rfl]
      · intro t ht he
        have hi := (norm_le_pi_norm (z.1 - fun i : ↥T => v i.val) (⟨t,ht⟩ : ↥T)).trans ha
        change ‖z.1 ⟨t,ht⟩-v t‖ ≤ _ at hi
        rw [he] at hi
        have re := (abs_le.mp ((Complex.abs_re_le_norm _).trans hi)).1
        have im := (Complex.abs_im_le_norm _).trans hi
        simp only [Complex.sub_re,Complex.one_re] at re
        simpa [α,ext,ht] using And.intro (show 1 - 8.824e-3 ≤ (z.1 ⟨t,ht⟩).re by linarith only [re]) (by simpa using im : |(z.1 ⟨t,ht⟩).im| ≤ 8.824e-3)
    clear from_rows diagonal residual L D ext block_solve E scaled_bounds curvature slope represent P
    have den_lower (m x d : ℝ) (hm65 : 65 ≤ m) (hd : 0 < d) (hdh : d ≤ 5)
        (hdx : d ≤ x) (hxm : x ≤ m/2) :
        3.1*d ≤ m*Real.sin (Real.pi*x/m) ∧ 2*x ≤ m*Real.sin (Real.pi*x/m) := by
      clear * - hm65 hd hdh hdx hxm
      have mm : 0 < m := by linarith only [hm65]
      have hx : 0 < x := hd.trans_le hdx
      let u := Real.pi*d/m
      have hu : 0 < u := by dsimp [u]; positivity
      have um : u*m = Real.pi*d := div_mul_cancel₀ _ mm.ne'
      have us : u ≤ 1/4 := by
        apply (div_le_iff₀ mm).mpr
        linarith only [hdh,hm65,mul_lt_mul_of_pos_right Real.pi_lt_d2 hd]
      have cub := Real.sin_gt_sub_cube hu
      have u3 : u^3 ≤ (1/4 : ℝ)^2*u := by
        linarith only [mul_nonneg (sub_nonneg.mpr us) (mul_nonneg hu.le (by linarith only [hu] : 0 ≤ 1/4 + u))]
      have line : 0.989*u ≤ Real.sin u := by linarith only [hu,cub,u3]
      have xt : Real.pi*x/m ≤ Real.pi/2 := (div_le_iff₀ mm).mpr (by
        linarith only [mul_le_mul_of_nonneg_left hxm Real.pi_pos.le])
      have mono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hu,Real.pi_pos] : -(Real.pi/2) ≤ u)
        xt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdx Real.pi_pos.le) mm.le)
      constructor
      · linarith only [hd,mul_le_mul_of_nonneg_left (line.trans mono) mm.le,
          mul_lt_mul_of_pos_right Real.pi_gt_d2 hd, congrArg (fun y : ℝ => 0.989*y) um]
      · have ch := Real.mul_le_sin (by positivity : 0 ≤ Real.pi*x/m) xt
        have q := mul_le_mul_of_nonneg_right ch mm.le
        calc
          2*x = (2/Real.pi*(Real.pi*x/m))*m := by field_simp
          _ ≤ Real.sin (Real.pi*x/m)*m := q
          _ = _ := mul_comm _ _
    have tail (z : ℝ) (hz : 0 < z) (N : ℕ) :
        (∑ j ∈ Finset.range N, 1/(z+j+1)^4) ≤ 1/(3*z^3)-1/(3*(z+N)^3) := by
      clear * - hz
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        push_cast
        have pos : 0 < z + N := by positivity
        have step (y : ℝ) (hy : 0 < y) :
            1/(y+1)^4 ≤ 1/(3*y^3) - 1/(3*(y+1)^3) := by
          field_simp
          linarith only [hy,sq_nonneg y,pow_pos hy 3]
        rw [← add_assoc]; linarith only [ih,step (z+N) pos]
    have den_log {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (hx' : x ≤ m/2) :
        0 ≤ Real.pi * Real.cos (Real.pi*x/m) ∧
        x*(Real.pi * Real.cos (Real.pi*x/m)) ≤ m*Real.sin (Real.pi*x/m) := by
      clear * - hm hx hx'
      let u := Real.pi*x/m
      have hu : 0 < u := by dsimp [u]; positivity
      have hh : u ≤ Real.pi/2 := (div_le_iff₀ hm).mpr (by
        linarith only [mul_le_mul_of_nonneg_left hx' Real.pi_pos.le])
      have hc := Real.cos_nonneg_of_mem_Icc (show u ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
        ⟨by linarith only [hu,Real.pi_pos],hh⟩)
      have uu : u * Real.cos u ≤ Real.sin u := by
        rcases hh.lt_or_eq with h|h
        · have htan := Real.le_tan hu.le h
          rw [Real.tan_eq_sin_div_cos] at htan
          exact (le_div_iff₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hu,Real.pi_pos],h⟩)).mp htan
        · simp [h]
      refine ⟨mul_nonneg Real.pi_pos.le hc, ?_⟩
      calc
        x*(Real.pi * Real.cos u) = m*(u*Real.cos u) := by dsimp [u]; field_simp
                                                           <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left uu hm.le
    have inverse_four (f g : ℝ → ℝ) (c x : ℝ)
        (df : ∀ y, HasDerivAt f (g y) y) (dg : HasDerivAt g (-c^2*f x) x)
        (hx : f x ≠ 0) :
        let B := fun y => 1 / f y ^ 4
        deriv B x = -4*g x / f x^5 ∧
        deriv (deriv B) x = 20*g x^2 / f x^6 + 4*c^2 / f x^4 := by
      clear * - df dg hx
      let B := fun y => 1 / f y ^ 4
      have first (y : ℝ) (hy : f y ≠ 0) : deriv B y = -4*g y / f y^5 := by
        have h := ((hasDerivAt_const y (1:ℝ)).div ((df y).pow 4) (pow_ne_zero 4 hy)).deriv
        refine h.trans ?_
        simp only [Pi.pow_apply]
        field_simp
        ring
      refine ⟨first x hx, ?_⟩
      have ev : deriv B =ᶠ[nhds x] (fun y => -4*g y / f y^5) :=
        ((df x).continuousAt.eventually_ne hx).mono (fun y hy => first y hy)
      rw [show deriv (deriv B) x = deriv (fun y => -4*g y / f y^5) x from ev.deriv_eq]
      refine (((dg.const_mul (-4)).div ((df x).pow 5) (pow_ne_zero 5 hx)).deriv).trans ?_
      simp only [Pi.pow_apply]
      field_simp
      ring
    have num_four (x : ℝ) :
        let A := fun y => Real.sin (Real.pi*y)^4
        let s := Real.sin (Real.pi*x)
        let c := Real.cos (Real.pi*x)
        deriv A x = 4*Real.pi*s^3*c ∧
        deriv (deriv A) x = 4*Real.pi^2*(3*s^2*c^2-s^4) := by
      clear * - angle
      let A := fun y => Real.sin (Real.pi*y)^4
      have f : deriv A = fun y => 4*Real.pi*Real.sin (Real.pi*y)^3*Real.cos (Real.pi*y) := by
        funext y
        exact (((angle y).sin.pow 4).deriv).trans (by ring)
      refine ⟨congrFun f x, ?_⟩
      change deriv (deriv A) x = _
      rw [f]
      exact (((((angle x).sin.pow 3).const_mul (4*Real.pi)).mul (angle x).cos).deriv).trans (by simp only [Pi.pow_apply]; ring)
    have inv_bounds {x F G c : ℝ} (hx : 0 < x) (hF : 0 < F) (hG : 0 ≤ G)
        (hlog : x*G ≤ F) :
        |-4*G/F^5| ≤ 4/x*(1/F^4) ∧
        |20*G^2/F^6+4*c^2/F^4| ≤ (20/x^2+4*c^2)*(1/F^4) := by
      clear * - hx hF hG hlog
      have hg : 0 ≤ G/F := by positivity
      have hh : G/F ≤ 1/x := by
        apply (div_le_div_iff₀ hF hx).mpr
        linarith
      have b : 0 ≤ 1/F^4 := by positivity
      constructor
      · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hG) (by positivity) : -4*G/F^5 ≤ 0)]
        calc
          _ = (4*(G/F))*(1/F^4) := by field_simp <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linear_combination (norm := ring_nf) 4*hh <;> norm_num) b
      · rw [abs_of_nonneg (by positivity : 0 ≤ 20*G^2/F^6+4*c^2/F^4)]
        calc
          _ = (20*(G/F)^2+4*c^2)*(1/F^4) := by field_simp <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by
            have hs := pow_le_pow_left₀ hg hh 2
            linear_combination (norm := ring_nf) 20*hs <;> norm_num) b
    have phase_bin (j : ℕ) (i : Fin 16) (x : ℝ)
        (lo : (i.val : ℝ)/16 ≤ x-j) (hi : x-j ≤ (i.succ.val : ℝ)/16) :
        |Real.sin (Real.pi*x)| ≤ max (AetherTrigGrid.sineUpper i.castSucc) (AetherTrigGrid.sineUpper i.succ) ∧
        |Real.cos (Real.pi*x)| ≤ max (AetherTrigGrid.cosineUpper i.castSucc) (AetherTrigGrid.cosineUpper i.succ) := by
      clear * - lo hi
      have b := AetherTrigGrid.intervals i (Real.pi*(x-j))
        (by linarith only [mul_le_mul_of_nonneg_left lo Real.pi_pos.le])
        (by linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le])
      rw [show Real.pi*x = Real.pi*(x-j) + j*Real.pi by ring,
        Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi]
      simpa [abs_mul, abs_pow] using b
    let H (x : ℝ) := kernel fc (m⁻¹*x)
    let A (y : ℝ) := Real.sin (Real.pi*y)^4
    let F (y : ℝ) := m*Real.sin ((Real.pi/m)*y)
    let G (y : ℝ) := Real.pi*Real.cos ((Real.pi/m)*y)
    let B (y : ℝ) := 1/F y^4
    have Fder (x : ℝ) : HasDerivAt F (G x) x := by
      have line : HasDerivAt (fun y : ℝ => (Real.pi/m)*y) (Real.pi/m) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.pi/m)
      exact (show G x = m*(Real.cos (Real.pi/m*x)*(Real.pi/m)) by dsimp [G]; field_simp <;> ring) ▸ line.sin.const_mul m
    have Gder (x : ℝ) : HasDerivAt G (-(Real.pi/m)^2*F x) x := by
      have line : HasDerivAt (fun y : ℝ => (Real.pi/m)*y) (Real.pi/m) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.pi/m)
      exact (show -(Real.pi/m)^2*F x = Real.pi*(-Real.sin (Real.pi/m*x)*(Real.pi/m)) by dsimp [F]; field_simp <;> ring) ▸ line.cos.const_mul Real.pi
    have Hprod {x : ℝ} (hx : F x ≠ 0) : H =ᶠ[nhds x] A*B := by
      filter_upwards [(Fder x).continuousAt.eventually_ne hx] with y hy
      have ns : Real.sin (Real.pi * (m⁻¹*y)) ≠ 0 := by
        intro h
        apply hy
        simp [F, show Real.pi/m*y = Real.pi*(m⁻¹*y) by ring, h]
      simp only [H,kernel,ns,if_false,Pi.mul_apply,A,B,F]
      change (Real.sin (m*Real.pi*(m⁻¹*y))/(m*Real.sin (Real.pi*(m⁻¹*y))))^4 = _
      rw [show m*Real.pi*(m⁻¹*y) = Real.pi*y by field_simp,
        show Real.pi*(m⁻¹*y) = Real.pi/m*y by ring, div_pow]
      ring
    have Hjets {x : ℝ} (hx : F x ≠ 0) :
        H x = A x*B x ∧ deriv H x = deriv A x*B x + A x*deriv B x ∧
        deriv (deriv H) x = deriv (deriv A) x*B x +
          2*deriv A x*deriv B x + A x*deriv (deriv B) x := by
      have h := Hprod hx
      have ca : ContDiffAt ℝ 2 A x := by dsimp [A]; fun_prop
      have cb : ContDiffAt ℝ 2 B x := by dsimp [B,F]; fun_prop (disch := exact pow_ne_zero 4 hx)
      refine ⟨h.eq_of_nhds, h.deriv_eq.trans (by
        rw [deriv_mul (ca.differentiableAt (by decide)) (cb.differentiableAt (by decide))]), h.deriv.deriv_eq.trans ?_⟩
      have dd := iteratedDeriv_mul ca cb
      simp [Finset.sum_range_succ, iteratedDeriv_succ] at dd
      linarith only [dd]
    clear angle
    let p : ℝ := 22/7
    have hp : Real.pi ≤ p := by dsimp [p]; linarith only [Real.pi_lt_d4]
    have num_caps {x s c : ℝ} (hs : |Real.sin (Real.pi*x)| ≤ s)
        (hc : |Real.cos (Real.pi*x)| ≤ c) :
        |A x| ≤ s^4 ∧ |deriv A x| ≤ 4*p*s^3*c ∧
        |deriv (deriv A) x| ≤ 4*p^2*max (3*s^2*c^2) (s^4) := by
      clear * - hs hc hp num_four
      obtain ⟨h1,h2⟩ := num_four x
      change deriv A x = _ at h1
      change deriv (deriv A) x = _ at h2
      have a0 : 0 ≤ s := (abs_nonneg _).trans hs
      have c0 : 0 ≤ c := (abs_nonneg _).trans hc
      have p0 := Real.pi_pos
      have sa : |A x| ≤ s^4 := by
        dsimp [A]; rw [abs_pow]; gcongr
      refine ⟨sa, ?_, ?_⟩
      · rw [h1]
        simp only [abs_mul, abs_pow, abs_of_pos Real.pi_pos, show |(4:ℝ)| = 4 by norm_num]
        gcongr <;> norm_num
      · rw [h2, abs_mul]
        have bound : |3*Real.sin (Real.pi*x)^2*Real.cos (Real.pi*x)^2 - Real.sin (Real.pi*x)^4|
            ≤ max (3*s^2*c^2) (s^4) := by
          have b : 3*Real.sin (Real.pi*x)^2*Real.cos (Real.pi*x)^2 ≤ 3*s^2*c^2 := by
            simpa only [sq_abs] using (show 3*|Real.sin (Real.pi*x)|^2*|Real.cos (Real.pi*x)|^2
              ≤ 3*s^2*c^2 from by gcongr)
          have a : Real.sin (Real.pi*x)^4 ≤ s^4 := (le_abs_self _).trans sa
          exact abs_le.mpr ⟨by linarith [le_max_right (3*s^2*c^2) (s^4),
            show 0 ≤ 3*Real.sin (Real.pi*x)^2*Real.cos (Real.pi*x)^2 by positivity],
            by linarith [le_max_left (3*s^2*c^2) (s^4), pow_nonneg (sq_nonneg (Real.sin (Real.pi*x))) 2,
              show 0 ≤ Real.sin (Real.pi*x)^4 by positivity]⟩
        rw [abs_of_nonneg (by positivity : 0 ≤ 4*Real.pi^2)]
        gcongr
    have den_caps {x X L : ℝ} (hX : 0 < X) (hXx : X ≤ x) (hxm : x ≤ m/2)
        (hL : 0 < L) (hl : L ≤ F x) :
        |B x| ≤ 1/L^4 ∧ |deriv B x| ≤ 4/X*(1/L^4) ∧
        |deriv (deriv B) x| ≤ (20/X^2 + 4*p^2/65^2)*(1/L^4) := by
      clear * - hX hXx hxm hL hl mm mm65 hp inverse_four Fder Gder inv_bounds den_log
      have hF := hL.trans_le hl
      have hx := hX.trans_le hXx
      obtain ⟨hg,hg'⟩ := den_log mm hx hxm
      rw [show Real.pi*x/m = Real.pi/m*x by ring] at hg hg'
      have v := inv_bounds (c := Real.pi/m) hx hF hg hg'
      obtain ⟨h1,h2⟩ := inverse_four F G (Real.pi/m) x Fder (Gder x) hF.ne'
      change deriv B x = _ at h1
      change deriv (deriv B) x = _ at h2
      have b : 1/(F x)^4 ≤ 1/L^4 := by gcongr
      have w : Real.pi/m ≤ p/65 := by gcongr
      refine ⟨(abs_of_nonneg (show 0 ≤ B x by dsimp [B]; positivity)).le.trans b, ?_, ?_⟩
      · rw [h1]; exact v.1.trans (by gcongr)
      · rw [h2]
        refine v.2.trans ?_
        rw [show 4*p^2/65^2 = 4*(p/65)^2 by ring]
        gcongr
    have envelope {x X L s c : ℝ} (hX : 0 < X) (hXx : X ≤ x) (hxm : x ≤ m/2)
        (hL : 0 < L) (hl : L ≤ F x) (hs : |Real.sin (Real.pi*x)| ≤ s)
        (hc : |Real.cos (Real.pi*x)| ≤ c) :
        let a := s^4
        let d := 4*p*s^3*c
        let e := 4*p^2*max (3*s^2*c^2) a
        |H x| ≤ a/L^4 ∧ |deriv H x| ≤ (d+4*a/X)/L^4 ∧
        |deriv (deriv H) x| ≤ (e+8*d/X+(20/X^2+4*p^2/65^2)*a)/L^4 := by
      clear * - hX hXx hxm hL hl hs hc hp num_caps den_caps Hjets
      dsimp only
      have ps : 0 ≤ p := Real.pi_pos.le.trans hp
      have ss := (abs_nonneg _).trans hs
      have cs := (abs_nonneg _).trans hc
      obtain ⟨a0,a1,a2⟩ := num_caps hs hc
      obtain ⟨b0,b1,b2⟩ := den_caps hX hXx hxm hL hl
      obtain ⟨v0,v1,v2⟩ := Hjets (hL.trans_le hl).ne'
      rw [v0,v1,v2]
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_mul, div_eq_mul_one_div]
        exact mul_le_mul a0 b0 (abs_nonneg _) (by positivity)
      · refine (abs_add_le ..).trans ?_
        simp only [abs_mul]
        calc
          _ ≤ (4*p*s^3*c)*(1/L^4)+s^4*(4/X*(1/L^4)) := by gcongr
          _ = _ := by ring
      · refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) (le_refl _)).trans ?_)
        simp only [abs_mul, show |(2:ℝ)| = 2 by norm_num]
        calc
          _ ≤ (4*p^2*max (3*s^2*c^2) (s^4))*(1/L^4) +
              2*(4*p*s^3*c)*(4/X*(1/L^4)) +
              s^4*((20/X^2+4*p^2/65^2)*(1/L^4)) := by gcongr
          _ = _ := by ring
    clear Hjets num_caps den_caps den_log inverse_four num_four inv_bounds Fder Gder Hprod
    have near_bin (j : Fin 4) (i : Fin 16) (x : ℝ)
        (lo : (i.val : ℝ)/16 ≤ x-(j.val+1)) (hi : x-(j.val+1) ≤ (i.succ.val : ℝ)/16)
        (hxm : x ≤ m/2) :
        let r := caps.getD j.val (0,0,0)
        |H x| ≤ (r.1 : ℝ)/1000000 ∧ |deriv H x| ≤ (r.2.1 : ℝ)/1000000 ∧
        |deriv (deriv H) x| ≤ (r.2.2 : ℝ)/1000000 := by
      clear * - lo hi hxm phase_bin bin_budget den_lower mm65 envelope
      let X : ℝ := j.val + 1 + (i.val : ℝ)/16
      let sn := max (S.getD i.val 0) (S.getD (i.val+1) 0)
      let cn := max (C.getD i.val 0) (C.getD (i.val+1) 0)
      let u : ℝ := sn/1000
      let w : ℝ := cn/1000
      have b := phase_bin (j.val+1) i x (by push_cast; exact lo) (by push_cast; exact hi)
      have co (a b : ℕ) : max ((a:ℝ)/1000) ((b:ℝ)/1000) = (max a b : ℕ)/1000 := by
        rw [Nat.cast_max, max_div_div_right (by norm_num : (0:ℝ) ≤ 1000)]
      change |Real.sin (Real.pi*x)| ≤ max ((S.getD i.val 0 : ℝ)/1000) ((S.getD (i.val+1) 0 : ℝ)/1000) ∧
        |Real.cos (Real.pi*x)| ≤ max ((C.getD i.val 0 : ℝ)/1000) ((C.getD (i.val+1) 0 : ℝ)/1000) at b
      simp only [co] at b
      have x0 : 0 < X := by dsimp [X]; positivity
      have x5 : X ≤ 5 := by
        dsimp [X]
        linarith only [show (j.val:ℝ) ≤ 3 by exact_mod_cast (show j.val ≤ 3 by omega),
          show (i.val:ℝ) ≤ 15 by exact_mod_cast (show i.val ≤ 15 by omega)]
      have xx : X ≤ x := by dsimp [X]; linarith only [lo]
      have de := (den_lower m x X mm65 x0 x5 xx hxm).1
      rw [show Real.pi*x/m = Real.pi/m*x by ring] at de
      obtain ⟨v0,v1,v2⟩ := envelope x0 xx hxm (show 0 < 3.1*X by positivity) de b.1 b.2
      obtain ⟨r0,r1,r2⟩ := bin_budget j i
      refine ⟨v0.trans ?_,v1.trans ?_,v2.trans ?_⟩
      all_goals dsimp only [X,p,sn,cn] 
      all_goals rw [show (3.1:ℝ) = 31/10 by norm_num]
      · have h := (Rat.cast_le (K := ℝ)).mpr r0
        push_cast at h ⊢
        exact h
      · have h := (Rat.cast_le (K := ℝ)).mpr r1
        push_cast at h ⊢
        exact h
      · have h := (Rat.cast_le (K := ℝ)).mpr r2
        push_cast at h ⊢
        exact h
    clear bin_budget phase_bin
    let tail0 : ℝ := 1
    let tail1 : ℝ := 4*p+4/5
    let tail2 : ℝ := 12*p^2+32*p/5+20/25+4*p^2/65^2
    let cap (k j : ℕ) : ℝ :=
      let r := caps.getD (j-1) (0,0,0)
      if j=0 then 0 else if j<5 then
        ((if k=0 then r.1 else if k=1 then r.2.1 else r.2.2 : ℕ) : ℝ)/1000000
      else (if k=0 then tail0 else if k=1 then tail1 else tail2)/(16*(j:ℝ)^4)
    have cap_nonneg (k j : ℕ) : 0 ≤ cap k j := by
      dsimp [cap,tail0,tail1,tail2,p]
      split_ifs <;> positivity
    have bin_all {x : ℝ} (hx : 1 ≤ x) (hxm : x ≤ m/2) :
        |H x| ≤ cap 0 ⌊x⌋₊ ∧ |deriv H x| ≤ cap 1 ⌊x⌋₊ ∧
        |deriv (deriv H) x| ≤ cap 2 ⌊x⌋₊ := by
      clear * - hx hxm near_bin den_lower mm65 envelope
      let j := ⌊x⌋₊
      have j1 : 1 ≤ j := Nat.le_floor (by simpa using hx)
      have xj : (j:ℝ) ≤ x := Nat.floor_le (by linarith)
      have jx : x < (j:ℝ)+1 := Nat.lt_floor_add_one x
      by_cases hj : j < 5
      · let i := ⌊16*(x-j)⌋₊
        have i16 : i < 16 := (Nat.floor_lt (by linarith : 0 ≤ 16*(x-j))).mpr (by push_cast; linarith)
        let z : Fin 4 := ⟨j-1,by omega⟩
        let b : Fin 16 := ⟨i,i16⟩
        have castz : (z.val:ℝ)+1 = j := by exact_mod_cast (show z.val+1=j by dsimp [z]; omega)
        have l : (b.val:ℝ)/16 ≤ x-(z.val+1) := by
          rw [castz]; linarith only [show (i:ℝ) ≤ 16*(x-j) from Nat.floor_le (by linarith)]
        have u : x-(z.val+1) ≤ (b.succ.val:ℝ)/16 := by
          rw [castz]; change x-j ≤ ((i+1:ℕ):ℝ)/16; push_cast
          linarith only [show 16*(x-j) < (i:ℝ)+1 from Nat.lt_floor_add_one _]
        have h := near_bin z b x l u hxm
        change _ ≤ cap 0 j ∧ _ ≤ cap 1 j ∧ _ ≤ cap 2 j
        simpa [cap,show j ≠ 0 by omega,hj,z] using h
      · have j5 : (5:ℝ) ≤ j := by exact_mod_cast (show 5 ≤ j by omega)
        have jpos : (0:ℝ) < j := by linarith
        have de := (den_lower m x 1 mm65 (by norm_num) (by norm_num) hx hxm).2
        rw [show Real.pi*x/m = Real.pi/m*x by ring] at de
        have low : 2*(j:ℝ) ≤ F x := by change _ ≤ m*_; linarith
        obtain ⟨h0,h1,h2⟩ := envelope (by norm_num : (0:ℝ)<5) (by linarith) hxm
          (show 0 < 2*(j:ℝ) by positivity) low (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
          (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
        change _ ≤ cap 0 j ∧ _ ≤ cap 1 j ∧ _ ≤ cap 2 j
        simp only [cap,if_neg (show j ≠ 0 by omega),if_neg hj]
        norm_num [tail0,tail1,tail2,p,mul_pow] at h0 h1 h2 ⊢
        exact ⟨h0,h1,h2⟩
    have sum_cap (k N : ℕ) :
        ∑ j ∈ Finset.range N, cap k j ≤ (∑ j ∈ Finset.range 5, cap k j) +
          (if k=0 then tail0 else if k=1 then tail1 else tail2)/(16*3*4^3) := by
      clear * - cap_nonneg tail
      let a := if k=0 then tail0 else if k=1 then tail1 else tail2
      have ha : 0 ≤ a := by dsimp [a,tail0,tail1,tail2,p]; split_ifs <;> positivity
      have inc : Finset.range N ⊆ Finset.range (5+N) := Finset.range_mono (by omega)
      apply (Finset.sum_le_sum_of_subset_of_nonneg inc (fun j _ _ => cap_nonneg k j)).trans
      rw [Finset.sum_range_add]
      apply add_le_add_right
      have eq (j : ℕ) : cap k (5+j) = (a/16)*(1/(4+(j:ℝ)+1)^4) := by
        simp only [cap,if_neg (show 5+j ≠ 0 by omega),if_neg (show ¬5+j<5 by omega)]
        change a/(16*((5+j:ℕ):ℝ)^4) = _
        push_cast
        rw [show 4+(j:ℝ)+1 = 5+j by ring]
        simp [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
      simp_rw [eq, ← Finset.mul_sum]
      have t := tail 4 (by norm_num) N
      calc
        _ ≤ (a/16)*(1/(3*4^3)) := mul_le_mul_of_nonneg_left
          (t.trans (sub_le_self _ (by positivity))) (by positivity)
        _ = _ := by dsimp [a]; ring
    have rescale (x : ℝ) :
        deriv H x = m⁻¹*deriv (kernel fc) (m⁻¹*x) ∧
        deriv (deriv H) x = m⁻¹^2*deriv (deriv (kernel fc)) (m⁻¹*x) := by
      have d : deriv H = fun y => m⁻¹*deriv (kernel fc) (m⁻¹*y) :=
        funext (deriv_comp_mul_left m⁻¹ (kernel fc))
      refine ⟨congrFun d x, ?_⟩
      rw [d, deriv_const_mul_field, deriv_comp_mul_left]
      change m⁻¹*(m⁻¹*_) = _
      ring
    have site_sep {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) (hne : s ≠ t) :
        1/((fc:ℝ)/2+1) ≤ dist (s : UnitAddCircle) (t : UnitAddCircle) := by
      clear * - hT hsep hs ht hne
      have mem {u : ℝ} (hu : u ∈ T) : u ∈ Set.Ico (0:ℝ) (0+1) := by simpa using hT u hu
      have e : (s : UnitAddCircle) ≠ (t : UnitAddCircle) := fun h =>
        hne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (mem hs) (mem ht)).mp h)
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp (hsep.trans
        (iInf_le_of_le (s : UnitAddCircle) (iInf_le_of_le (Finset.mem_image_of_mem _ hs)
        (iInf_le_of_le (t : UnitAddCircle) (iInf_le_of_le (Finset.mem_image_of_mem _ ht) (iInf_le _ e))))))
    have lifted_sep {s t a b : ℝ} (hs : s ∈ T) (ht : t ∈ T) (hne : s ≠ t)
        (hab : ((a-b : ℝ) : UnitAddCircle) = ((s-t : ℝ) : UnitAddCircle)) :
        1 ≤ |((fc : ℝ)/2+1)*a - ((fc : ℝ)/2+1)*b| := by
      clear * - site_sep hfc hs ht hne hab
      have sep := site_sep hs ht hne
      rw [dist_eq_norm, ← AddCircle.coe_sub, ← hab] at sep
      have db : 1/((fc:ℝ)/2+1) ≤ |a-b| := sep.trans QuotientAddGroup.norm_mk_le_norm
      have pos : 0 < (fc : ℝ) := by exact_mod_cast (show 0 < fc by omega)
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (fc : ℝ)/2+1)]
      exact (by simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < (fc:ℝ)/2+1)).mp db)
    have pack_side (U : Finset ℝ) (x f : ℝ → ℝ) (cap : ℕ → ℝ) (N : ℕ)
        (hx : ∀ t ∈ U, 0 ≤ x t) (hr : ∀ t ∈ U, ⌊x t⌋₊ < N)
        (hs : ∀ s ∈ U, ∀ t ∈ U, s ≠ t → 1 ≤ |x s-x t|)
        (hb : ∀ t ∈ U, f t ≤ cap ⌊x t⌋₊) (hc : ∀ j, 0 ≤ cap j) :
        ∑ t ∈ U, f t ≤ ∑ j ∈ Finset.range N, cap j := by
      clear * - hx hr hs hb hc
      let bin := fun t => ⌊x t⌋₊
      have inj : Set.InjOn bin U := by
        intro s hS t hT eq
        by_contra ne
        have h := hs s hS t hT ne
        change ⌊x s⌋₊ = ⌊x t⌋₊ at eq
        have a := Nat.floor_le (hx s hS)
        have b := Nat.lt_floor_add_one (x s)
        rw [eq] at a b
        have lt : |x s-x t| < 1 := abs_lt.mpr ⟨by linarith only [a,Nat.lt_floor_add_one (x t)],
          by linarith only [b,Nat.floor_le (hx t hT)]⟩
        exact h.not_gt lt
      calc
        _ ≤ ∑ t ∈ U, cap (bin t) := Finset.sum_le_sum hb
        _ = ∑ j ∈ U.image bin, cap j := (Finset.sum_image inj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
          intro j hj
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_range.mpr (hr t ht)) (fun j _ _ => hc j)
    let lift (t s : ℝ) : ℝ := (AddCircle.equivIco 1 (-(1/2 : ℝ)) ((s-t : ℝ) : UnitAddCircle)).val
    have lift_eq (t s : ℝ) : ((lift t s : ℝ) : UnitAddCircle) = ((s-t : ℝ) : UnitAddCircle) :=
      AddCircle.coe_equivIco
    have kernel_period : Function.Periodic (kernel fc) 1 := by
      have coef : (fc : ℝ) / 2 + 1 = ((n+1 : ℕ) : ℝ) := by rw [hn]; push_cast; ring
      intro x
      simp only [kernel, coef, mul_add, mul_one, Real.sin_add_pi, neg_eq_zero]
      split_ifs
      · rfl
      · rw [Real.sin_add_nat_mul_pi]
        have sign : ((-1 : ℝ) ^ (n + 1)) ^ 4 = 1 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]
          norm_num
        rw [div_pow, mul_pow, sign, one_mul, div_pow, mul_neg]
        ring
    have deriv_period : Function.Periodic (deriv (kernel fc)) 1 := by
      intro x
      rw [← deriv_comp_add_const]
      exact congrArg (fun f : ℝ → ℝ => deriv f x) (funext kernel_period)
    have second_period : Function.Periodic (deriv (deriv (kernel fc))) 1 := by
      intro x
      rw [← deriv_comp_add_const]
      exact congrArg (fun f : ℝ → ℝ => deriv f x) (funext deriv_period)
    have absolute_lift (f : ℝ → ℝ) (period : Function.Periodic f 1)
        (symm : ∀ x, |f (-x)| = |f x|) (t s : ℝ) : |f (t-s)| = |f (abs (lift t s))| := by
      have he : f (lift t s) = f (s-t) := congrArg period.lift (lift_eq t s)
      rw [← neg_sub s t, symm, ← he]
      rcases le_total 0 (lift t s) with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, symm]
    have oddD (x : ℝ) : deriv (kernel fc) (-x) = -deriv (kernel fc) x := by
      have h := deriv_comp_neg (kernel fc) x
      rw [ke] at h
      linarith
    have evenDD (x : ℝ) : deriv (deriv (kernel fc)) (-x) = deriv (deriv (kernel fc)) x := by
      have h := deriv_comp_neg (deriv (kernel fc)) x
      rw [funext oddD] at h
      simpa using (neg_inj.mp (by simpa only [deriv.fun_neg] using h)).symm
    have lift_bound (t s : ℝ) : |lift t s| ≤ 1/2 := by
      have h := (AddCircle.equivIco 1 (-(1/2 : ℝ)) ((s-t : ℝ) : UnitAddCircle)).property
      exact abs_le.mpr ⟨h.1, by linarith only [show lift t s < -(1/2 : ℝ)+1 from h.2]⟩
    have lsep (t s u : ℝ) (hs : s ∈ T) (hu : u ∈ T) (hne : s ≠ u) :
        1 ≤ |m*lift t s - m*lift t u| := by
      apply lifted_sep hs hu hne
      simp only [AddCircle.coe_sub, lift_eq]
      abel
    have row_pack (t : ℝ) (f : ℝ → ℝ) (cap : ℕ → ℝ)
        (hb : ∀ s ∈ T.erase t, f s ≤ cap ⌊|m*lift t s|⌋₊)
        (hc : ∀ j, 0 ≤ cap j) :
        ∑ s ∈ T.erase t, f s ≤ 2 * ∑ j ∈ Finset.range (⌊m/2⌋₊+1), cap j := by
      clear * - lift_bound lsep pack_side hb hc
      let U := T.erase t
      let P := fun s => 0 ≤ m*lift t s
      have side (Q : ℝ → Prop) [DecidablePred Q]
          (sg : ∀ s ∈ U.filter Q, ∀ u ∈ U.filter Q,
            abs (abs (m*lift t s) - abs (m*lift t u)) = |m*lift t s - m*lift t u|) :
          ∑ s ∈ U.filter Q, f s ≤ ∑ j ∈ Finset.range (⌊m/2⌋₊+1), cap j := by
        have sub {s} (hs : s ∈ U.filter Q) : s ∈ T.erase t := (Finset.mem_filter.mp hs).1
        refine pack_side _ (fun s => |m*lift t s|) _ _ _ (fun _ _ => abs_nonneg _) ?_
          (fun s hs u hu ne => (sg s hs u hu).symm ▸
            lsep t s u (Finset.mem_of_mem_erase (sub hs)) (Finset.mem_of_mem_erase (sub hu)) ne)
          (fun s hs => hb s (sub hs)) hc
        intro s _
        apply Nat.lt_succ_of_le
        apply Nat.floor_le_floor
        have hm : 0 ≤ m := by dsimp [m]; positivity
        rw [abs_mul, abs_of_nonneg hm]
        linarith only [mul_le_mul_of_nonneg_left (lift_bound t s) hm]
      have hp := side P (fun s hs u hu => by
        rw [abs_of_nonneg (show 0 ≤ m*lift t s from (Finset.mem_filter.mp hs).2),
          abs_of_nonneg (show 0 ≤ m*lift t u from (Finset.mem_filter.mp hu).2)])
      have hn := side (fun s => ¬ P s) (fun s hs u hu => by
        rw [abs_of_neg (lt_of_not_ge (show ¬ 0 ≤ m*lift t s from (Finset.mem_filter.mp hs).2)),
          abs_of_neg (lt_of_not_ge (show ¬ 0 ≤ m*lift t u from (Finset.mem_filter.mp hu).2)),
          neg_sub_neg, abs_sub_comm])
      rw [← Finset.sum_filter_add_sum_filter_not U P]
      linarith only [hp,hn]
    have row_est (t : ℝ) (ht : t ∈ T) (k : ℕ) :
        ∑ s ∈ T.erase t, |jet k (t-s)| ≤
          (if k=0 then 0.0073 else if k=1 then 0.077 else 0.92) := by
      clear * - lifted_sep lift_eq lift_bound ke oddD evenDD kernel_period deriv_period second_period absolute_lift bin_all rescale row_pack sum_cap cap_nonneg mm ht
      have hb (s : ℝ) (hs : s ∈ T.erase t) :
          |jet k (t-s)| ≤ cap k ⌊|m*lift t s|⌋₊ := by
        let x := |m*lift t s|
        have x1 : 1 ≤ x := by
          have h := lifted_sep (Finset.mem_of_mem_erase hs) ht (Finset.ne_of_mem_erase hs)
            (a := lift t s) (b := 0) (by simpa using lift_eq t s)
          simpa [x] using h
        have hh : x ≤ m/2 := by
          dsimp [x]; rw [abs_mul, abs_of_pos mm]
          linarith only [mul_le_mul_of_nonneg_left (lift_bound t s) mm.le]
        have xx : m⁻¹*x = |lift t s| := by
          dsimp [x]; rw [abs_mul, abs_of_pos mm, inv_mul_cancel_left₀ mm.ne']
        obtain ⟨h0,h1,h2⟩ := bin_all x1 hh
        obtain ⟨d1,d2⟩ := rescale x
        rw [show H x = kernel fc (m⁻¹*x) from rfl,xx] at h0
        rw [d1,xx,abs_mul] at h1
        rw [d2,xx,abs_mul] at h2
        by_cases k0 : k=0
        · simpa only [jet,k0,if_true,absolute_lift _ kernel_period
            (fun x => congrArg abs (congrFun ke x)) t s] using
            (show |kernel fc (t-s)| ≤ cap 0 ⌊x⌋₊ from
              (absolute_lift _ kernel_period (fun x => congrArg abs (congrFun ke x)) t s).trans_le h0)
        by_cases k1 : k=1
        · subst k
          simpa only [jet,x,if_false,if_true,one_ne_zero,abs_mul,
            absolute_lift _ deriv_period (fun y => by rw [oddD,abs_neg]) t s] using h1
        · simpa only [jet,x,if_neg k0,if_neg k1,abs_mul,cap,
            if_neg (by decide : ¬2=0),if_neg (by decide : ¬2=1),
            absolute_lift _ second_period (fun y => by rw [evenDD]) t s] using h2
      apply (row_pack t _ _ hb (cap_nonneg k)).trans
      apply (mul_le_mul_of_nonneg_left (sum_cap k _) (by norm_num : (0:ℝ) ≤ 2)).trans
      simp only [Finset.sum_range_succ,Finset.sum_range_zero]
      by_cases e : k=0
      · subst k
        change 2*(0+0+2806/1000000+316/1000000+78/1000000+28/1000000+1/(16*3*4^3):ℝ) ≤ 0.0073
        norm_num1
      by_cases e' : k=1
      · subst k
        change 2*(0+0+29537/1000000+2566/1000000+576/1000000+194/1000000+
          (4*(22/7)+4/5)/(16*3*4^3):ℝ) ≤ 0.077
        norm_num1
      · simp only [cap,if_neg e,if_neg e']
        change 2*(0+0+379545/1000000+26367/1000000+5344/1000000+1709/1000000+
          (12*(22/7)^2+32*(22/7)/5+20/25+4*(22/7)^2/65^2)/(16*3*4^3):ℝ) ≤ 0.92
        norm_num1
    exact fun k t ht => row_est t ht k
  decide +kernel

end SuperResolution


namespace SuperResolution
open MeasureTheory
theorem attachSpectrum (fc : ℕ) (hfc : 128 ≤ fc) (spec : ∀ n : ℕ, 2*n ≤ fc → ∃ a : ℤ → ℂ, ∀ t : ℝ, trigPoly fc a t = ((kernel (2*n) t : ℝ):ℂ)) (T : Finset UnitAddCircle)
    (hsep : ENNReal.ofReal (2 / fc) ≤ minSep T)
    (v : UnitAddCircle → ℂ) (hv : ∀ t ∈ T, ‖v t‖ = 1) :
    ∃ c : ℤ → ℂ, (∀ t ∈ T, trigPoly fc c t = v t) ∧ ∀ t, t ∉ T → ‖trigPoly fc c t‖ < 1 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · refine ⟨0, by simp, ?_⟩
    simp [trigPoly]
  have derive (c : ℤ → ℂ) (x : ℝ) :
      HasDerivAt (fun y : ℝ => trigPoly fc c y)
        (trigPoly fc (fun k => c k * (2 * Real.pi * Complex.I * k)) x) x := by
    apply HasDerivAt.fun_sum
    intro k _
    simpa only [Complex.ofReal_one, div_one, mul_assoc] using
      (hasDerivAt_fourier 1 k x).const_mul (c k)
  have combine (a b : ℤ → ℂ) (α β : UnitAddCircle → ℂ) :
      ∃ c : ℤ → ℂ, ∀ x, trigPoly fc c x =
        ∑ s ∈ T, (α s * trigPoly fc a (x-s) + β s * trigPoly fc b (x-s)) := by
    let phase := fun (k : ℤ) (s : UnitAddCircle) => fourier k (-s)
    have shift (k : ℤ) (s x : UnitAddCircle) :
        fourier k (x-s) = phase k s * fourier k x := by
      simp only [phase,fourier_apply,sub_eq_add_neg,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
      ring
    refine ⟨fun k => ∑ s ∈ T, (α s * a k + β s * b k) * phase k s, ?_⟩
    intro x
    unfold trigPoly
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, shift]
    apply Finset.sum_congr rfl
    intro k _
    ring
  let n := fc/2
  have nlo : 128 ≤ 2*n := by dsimp [n]; omega
  have ncut : 2*n ≤ fc := by dsimp [n]; omega
  have next : fc ≤ 2*n+1 := by dsimp [n]; omega
  let rep (s : UnitAddCircle) := (AddCircle.equivIco 1 0 s : ℝ)
  have co (s : UnitAddCircle) : (rep s : UnitAddCircle) = s := AddCircle.coe_equivIco ..
  have inj : Function.Injective rep := by
    intro s u h
    simpa only [co] using congrArg (fun r : ℝ => (r : UnitAddCircle)) h
  let S := T.image rep
  have hS (y : ℝ) (hy : y ∈ S) : 0 ≤ y ∧ y < 1 := by
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
    simpa [rep] using (AddCircle.equivIco 1 0 s).property
  have eS : circlePts S = T := by
    ext y
    simp only [circlePts,S,Finset.mem_image]
    constructor
    · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
      simpa only [co] using hs
    · intro hy
      exact ⟨rep y,⟨y,hy,rfl⟩,co y⟩
  have hf : 0 < (fc:ℝ) := by exact_mod_cast (show 0 < fc by omega)
  have sc : ENNReal.ofReal (1/(((2*n:ℕ):ℝ)/2+1)) ≤ minSep (circlePts S) := by
    rw [eS]
    apply le_trans (ENNReal.ofReal_le_ofReal ?_) hsep
    apply (div_le_div_iff₀ (by positivity) hf).2
    have e : (fc:ℝ) ≤ 2*(n:ℝ)+1 := by exact_mod_cast next
    push_cast
    linarith
  let vals (y : ℝ) := v (y : UnitAddCircle)
  have hvals (s : ℝ) (hs : s ∈ S) : ‖vals s‖ = 1 := by
    apply hv
    rw [← eS]
    exact Finset.mem_image_of_mem _ hs
  have even : Even (2*n) := ⟨n,by omega⟩
  obtain ⟨α,β,interp,_⟩ := SuperResolution.scaledCoefficients (2*n) nlo even S hS sc vals hvals
  obtain ⟨s,hs⟩ := hT
  have strict := SuperResolution.scaledStrict (2*n) nlo even S hS sc vals hvals α β interp (rep s) (Finset.mem_image_of_mem _ hs)
  obtain ⟨a,ha⟩ := spec n ncut
  let b (k : ℤ) := a k * (2 * Real.pi * Complex.I * k)
  have db (x : ℝ) : trigPoly fc b x = ((deriv (kernel (2*n)) x : ℝ):ℂ) := by
    have d := derive a x
    have E : (fun y : ℝ => trigPoly fc a y) = (fun y : ℝ => ((kernel (2*n) y : ℝ):ℂ)) := funext ha
    have re : kernel (2*n) = Complex.re ∘ (fun y : ℝ => trigPoly fc a y) := by
      funext y
      simp [ha,Function.comp_def]
    have h : DifferentiableAt ℝ (kernel (2*n)) x := by
      rw [re]; exact Complex.differentiable_re.differentiableAt.comp x d.differentiableAt
    rw [E] at d
    exact d.unique h.hasDerivAt.ofReal_comp
  obtain ⟨c,hc⟩ := combine a b (fun z => α (rep z)) (fun z => β (rep z))
  have agrees (t : UnitAddCircle) : trigPoly fc c t = dualPoly (2*n) S α β (rep t) := by
    rw [hc]
    unfold dualPoly
    rw [show S = T.image rep from rfl, Finset.sum_image (fun a _ b _ h => inj h)]
    apply Finset.sum_congr rfl
    intro y hy
    rw [← ha (rep t-rep y), ← db (rep t-rep y)]
    simp only [AddCircle.coe_sub,co]
  refine ⟨c,?_,?_⟩
  · intro t ht
    rw [agrees,(interp (rep t) (Finset.mem_image_of_mem _ ht)).1]
    simp [vals,co]
  · intro t ht
    rw [agrees]
    apply strict
    simpa only [eS,co] using ht

end SuperResolution

section
open Complex Finset
namespace AetherFejer
noncomputable def wave (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*I)
theorem wave_norm (x : ℝ) : ‖wave x‖=1 := Complex.norm_exp_ofReal_mul_I _
theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave,add_mul,Complex.exp_add]
theorem wave_trig (x : ℝ) : wave x = (Real.cos x:ℂ) + (Real.sin x:ℂ)*I := by
  rw [wave,Complex.exp_mul_I,Complex.ofReal_sin,Complex.ofReal_cos]
theorem wave_neg (x : ℝ) : wave (-x) = starRingEnd ℂ (wave x) := by
  simp only [wave_trig,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]; ring
theorem wave_nat (x : ℝ) (n : ℕ) : wave ((n:ℝ)*x) = (wave x)^n := by
  induction n with
  | zero => simp [wave]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,wave_add,ih,pow_succ]

theorem chord (x : ℝ) : ‖wave (2*x)-1‖ = 2*|Real.sin x| := by
  have id : wave (2*x)-1 = wave x * (2*(Real.sin x:ℂ)*I) := by
    have e : wave x * wave (-x) = 1 := by rw [← wave_add];simp [wave]
    have h : wave x - wave (-x) = 2*(Real.sin x:ℂ)*I := by
      rw [wave_trig,wave_trig,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
      ring
    rw [← h,mul_sub, e,← wave_add]
    ring_nf
  rw [id,norm_mul,wave_norm,one_mul,norm_mul,Complex.norm_I,mul_one,norm_mul]
  rw [Complex.norm_real,Real.norm_eq_abs]
  norm_num

theorem geometric_norm {x : ℝ} (hx : Real.sin x ≠ 0) (M : ℕ) :
    ‖∑ a : Fin M, wave ((a.val:ℝ)*(2*x))‖ = |Real.sin (M*x) / Real.sin x| := by
  have nz : wave (2*x) ≠ 1 := by
    intro h
    have z:=chord x
    rw [h,sub_self,norm_zero] at z
    have := abs_pos.mpr hx
    linarith
  simp_rw [wave_nat]
  rw [Fin.sum_univ_eq_sum_range (fun a => (wave (2*x))^a),geom_sum_eq nz,norm_div, ← wave_nat]
  rw [show (M:ℝ)*(2*x)=2*((M:ℝ)*x) by ring, chord,chord,abs_div]
  ring
end AetherFejer

namespace AetherEvenKernel
open SuperResolution Complex AetherFejer
theorem spectrum (fc n : ℕ) (hnfc : 2*n ≤ fc) :
    ∃ a : ℤ → ℂ, ∀ t : ℝ, trigPoly fc a t = ((kernel (2*n) t : ℝ) : ℂ) := by
  classical
  have collect {ι : Type} (S : Finset ι) (freq : ι → ℤ) (a : ι → ℂ)
      (hf : ∀ i ∈ S, freq i ∈ Finset.Icc (-(fc : ℤ)) fc) :
      ∃ c : ℤ → ℂ, ∀ x : UnitAddCircle,
        trigPoly fc c x = ∑ i ∈ S, a i * fourier (freq i) x := by
    refine ⟨fun k => ∑ i ∈ S, if k = freq i then a i else 0, ?_⟩
    intro x
    unfold trigPoly
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simp [ite_mul, hf i hi]
  have jackson (n : ℕ) (hn : 2*n ≤ fc) :
      ∃ c : ℤ → ℂ, ∀ x : UnitAddCircle, trigPoly fc c x =
        ((∑ j ∈ Finset.range (n+1), fourier (j : ℤ) x) *
         (∑ j ∈ Finset.range (n+1), fourier (-(j : ℤ)) x))^2 := by
    let R := Finset.range (n+1)
    let S := (R ×ˢ R) ×ˢ (R ×ˢ R)
    let f := fun i : (ℕ × ℕ) × (ℕ × ℕ) =>
      ((i.1.1 : ℤ) + -(i.1.2 : ℤ)) + ((i.2.1 : ℤ) + -(i.2.2 : ℤ))
    obtain ⟨c,hc⟩ := collect S f (fun _ => 1) (by
      rintro ⟨⟨i,j⟩,k,l⟩ h
      simp [S,R] at h
      apply Finset.mem_Icc.mpr
      dsimp [f]
      constructor <;> omega)
    refine ⟨c, fun x => ?_⟩
    rw [hc, pow_two]
    have prod (A B : (ℕ × ℕ) → ℂ) :
        (∑ i ∈ R ×ˢ R, A i) * (∑ j ∈ R ×ˢ R, B j) =
        ∑ i ∈ S, A i.1 * B i.2 := by
      exact (Finset.sum_mul_sum _ _ A B).trans (Finset.sum_product (R ×ˢ R) (R ×ˢ R) (fun ij => A ij.1 * B ij.2)).symm
    have pair : (∑ j ∈ R, fourier (j : ℤ) x) * (∑ j ∈ R, fourier (-(j : ℤ)) x) =
        ∑ i ∈ R ×ˢ R, fourier (i.1 : ℤ) x * fourier (-(i.2 : ℤ)) x := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
    change _ = ((∑ j ∈ R, _) * ∑ j ∈ R, _) * ((∑ j ∈ R, _) * ∑ j ∈ R, _)
    rw [pair, prod]
    simp only [f, one_mul, fourier_add]
  obtain ⟨c,hc⟩ := jackson n hnfc
  let m : ℝ := (n:ℝ)+1
  have mp : 0 < m := by dsimp [m]; positivity
  refine ⟨fun k => c k / (m:ℂ)^4,?_⟩
  intro t
  let x := Real.pi*t
  let Z := ∑ j ∈ Finset.range (n+1), fourier (j:ℤ) (t : UnitAddCircle)
  have conjZ : ∑ j ∈ Finset.range (n+1), fourier (-(j:ℤ)) (t : UnitAddCircle) = starRingEnd ℂ Z := by
    simp only [Z,fourier_neg,map_sum]
  have hZ : Z = ∑ j : Fin (n+1), wave ((j.val:ℝ)*(2*x)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => wave ((j:ℝ)*(2*x)))]
    apply Finset.sum_congr rfl
    intro j hj
    rw [fourier_coe_apply]
    dsimp [wave,x]
    push_cast
    congr 1
    ring
  have eq : trigPoly fc (fun k => c k/(m:ℂ)^4) t = ((‖Z‖:ℝ):ℂ)^4 / (m:ℂ)^4 := by
    have scale : trigPoly fc (fun k => c k/(m:ℂ)^4) t = trigPoly fc c t / (m:ℂ)^4 := by
      unfold trigPoly
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [scale,hc,conjZ]
    change (Z*starRingEnd ℂ Z)^2 / _ = _
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [eq]
  have cut : ((2*n:ℕ):ℝ)/2+1=m := by dsimp [m];push_cast;ring
  unfold kernel
  rw [cut]
  change _ = ((if Real.sin x=0 then 1 else (Real.sin (m*Real.pi*t)/(m*Real.sin x))^4 : ℝ) : ℂ)
  by_cases hx : Real.sin x = 0
  · rw [if_pos hx]
    have hh := chord x
    rw [hx,abs_zero,mul_zero,norm_eq_zero,sub_eq_zero] at hh
    have hnorm : ‖Z‖ = m := by
      rw [hZ]
      simp only [wave_nat,hh,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one,m]
      rw [show ((n:ℂ)+1) = (((n:ℝ)+1:ℝ):ℂ) by push_cast <;> rfl,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [hnorm,div_self (pow_ne_zero 4 (by exact_mod_cast mp.ne'))]
    norm_num
  · rw [if_neg hx]
    have h := geometric_norm hx (n+1)
    rw [← hZ] at h
    push_cast at h
    rw [h,show m*Real.pi*t=m*x by dsimp [x];ring]
    change (((|Real.sin (m*x)/Real.sin x|:ℝ):ℂ)^4/(m:ℂ)^4) = _
    norm_cast
    have h4 (a : ℝ) : |a|^4 = a^4 := by rw [show 4=2*2 by decide,pow_mul,pow_mul,sq_abs]
    rw [h4]
    field_simp
    <;> ring
end AetherEvenKernel

end
namespace SuperResolution
open MeasureTheory
theorem fullBandCertificate (fc : ℕ) (hfc : 128 ≤ fc) (T : Finset UnitAddCircle)
    (hsep : ENNReal.ofReal (2 / fc) ≤ minSep T)
    (v : UnitAddCircle → ℂ) (hv : ∀ t ∈ T, ‖v t‖ = 1) :
    ∃ c : ℤ → ℂ, (∀ t ∈ T, trigPoly fc c t = v t) ∧ ∀ t, t ∉ T → ‖trigPoly fc c t‖ < 1 := by
  exact attachSpectrum fc hfc (AetherEvenKernel.spectrum fc) T hsep v hv
end SuperResolution
end

open MeasureTheory

namespace SuperResolution

theorem _root_.solution :
    (∃ a : ℝ, 0 < a ∧ ∀ (N fc : ℕ), 128 ≤ fc → 2 * fc + 1 ≤ N → ∀ T : Finset (Fin N),
      ENNReal.ofReal (2 / fc) ≤ minSep (T.image (gridPt N)) →
      ∀ h : Fin N → ℂ, (∀ k : ℤ, |k| ≤ fc → partialFourier h k = 0) →
        l1norm (projT T h) ≤ (1 - a / srf N fc ^ 2) * l1norm (projT Tᶜ h)) ∧
    (∀ (N fc : ℕ), 128 ≤ fc → Even fc → 2 * fc + 1 ≤ N → (fc : ℝ) / N ≤ 0.1649 →
      ∀ T : Finset (Fin N), ENNReal.ofReal (2.5 / fc) ≤ minSep (T.image (gridPt N)) →
      ∀ h : Fin N → ℂ, (∀ k : ℤ, |k| ≤ fc → partialFourier h k = 0) →
        l1norm (projT T h) ≤ (1 - 0.3353 * ((fc : ℝ) / N) ^ 2) * l1norm (projT Tᶜ h)) := by
  classical
  let cert (N fc : ℕ) (T : Finset (Fin N)) (ρ : ℝ) :=
    ∀ v : UnitAddCircle → ℂ, (∀ t ∈ T.image (gridPt N), ‖v t‖ = 1) →
      ∃ c : ℤ → ℂ, (∀ t ∈ T.image (gridPt N), trigPoly fc c t = v t) ∧
        ∀ i ∈ Tᶜ, ‖trigPoly fc c (gridPt N i)‖ ≤ ρ
  suffices certificates :
      (∃ b : ℝ, 0 < b ∧ ∀ (N fc : ℕ), 128 ≤ fc → 2 * fc + 1 ≤ N →
        ∀ T : Finset (Fin N), ENNReal.ofReal (2 / fc) ≤ minSep (T.image (gridPt N)) →
          cert N fc T (1 - b * ((fc : ℝ) / N)^2)) ∧
      (∀ (N fc : ℕ), 128 ≤ fc → Even fc → 2 * fc + 1 ≤ N → (fc : ℝ)/N ≤ 0.1649 →
        ∀ T : Finset (Fin N), ENNReal.ofReal (2.5 / fc) ≤ minSep (T.image (gridPt N)) →
          cert N fc T (1 - 0.3353 * ((fc : ℝ) / N)^2)) by
    obtain ⟨⟨b,hb,H⟩,H'⟩ := certificates
    constructor
    · refine ⟨b/9, by positivity, ?_⟩
      intro N fc hf hn T hs h hz
      have bound := reduceToInterpolation T _ (H N fc hf hn T hs) h hz
      apply bound.trans
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have f : (1:ℝ) ≤ fc := by exact_mod_cast (show 1 ≤ fc by omega)
      have n : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have p : 0 < (2 * (fc:ℝ) + 1) := by linarith
      have sq := pow_le_pow_left₀ p.le (show 2*(fc:ℝ)+1 ≤ 3*fc by linarith) 2
      unfold srf
      field_simp [n.ne', p.ne']
      linarith only [mul_le_mul_of_nonneg_left sq hb.le]
    · intro N fc hf he hn hr T hs h hz
      exact reduceToInterpolation T _ (H' N fc hf he hn hr T hs) h hz
  constructor
  · refine ⟨0.000001, by norm_num, ?_⟩
    intro N fc hf hn T hs v hv
    apply kernelCert N fc hf T hs v hv
    intro n nlo ncut next S hS eS vals hvals α β eq sc
    have even : Even (2*n) := ⟨n,by omega⟩
    have nn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have ff : (0:ℝ) < fc := by exact_mod_cast (show 0 < fc by omega)
    have ratio : (fc:ℝ)/N ≤ 1 := (div_le_one nn).mpr (by exact_mod_cast (show fc ≤ N by omega))
    intro i hi
    by_cases near : ∃ j ∈ T, dist (gridPt N i) (gridPt N j) ≤ 0.1649 / ((2*n:ℕ):ℝ)
    · obtain ⟨j,hj,hd⟩ := near
      have hj' : (j.val:ℝ)/N ∈ S := by rw [eS]; exact Finset.mem_image_of_mem _ hj
      have h := quantitativeNear (2*n) nlo even S hS sc vals hvals α β eq 0.01647 0.05 (by norm_num) (by norm_num) (SuperResolution.aetherAnyCoefficients _ nlo even S hS sc vals hvals α β eq) ((j.val:ℝ)/N) hj' ((i.val:ℝ)/N) hd
      have spacing := gridSpacing i j (fun e => Finset.mem_compl.mp hi (e ▸ hj))
      change _ ≤ 1 - 0.05 * ((2*n:ℕ):ℝ)^2 * dist (gridPt N i) (gridPt N j)^2 at h
      have f : (fc:ℝ) ≤ 2*((2*n:ℕ):ℝ) := by exact_mod_cast (show fc ≤ 2*(2*n) by omega)
      have scaled : (fc:ℝ)/N ≤ 2*((2*n:ℕ):ℝ)*dist (gridPt N i) (gridPt N j) := calc
        _ ≤ (2*((2*n:ℕ):ℝ))/N := div_le_div_of_nonneg_right f nn.le
        _ = _ * (1 / (N:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left spacing (by positivity)
      linarith only [h,pow_le_pow_left₀ (div_nonneg ff.le nn.le) scaled 2,
        sq_nonneg (((2*n:ℕ):ℝ)*dist (gridPt N i) (gridPt N j))]
    · push_neg at near
      have h := outer (2*n) nlo S hS sc vals hvals α β 0.01647 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (SuperResolution.aetherAnyCoefficients _ nlo even S hS sc vals hvals α β eq) even ((i.val:ℝ)/N) (by
          rw [eS]; intro s hs; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs; exact near j hj)
      linarith only [h,pow_le_pow_left₀ (div_nonneg ff.le nn.le) ratio 2]
  · intro N fc hf he hn hr T hs v hv
    have ff : (0:ℝ) < fc := by exact_mod_cast (show 0 < fc by omega)
    have nn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hs' := (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 2.5) ff.le)).trans hs
    apply kernelCert N fc hf T hs' v hv
    intro n nlo ncut next S hS eS vals hvals α β eq sc
    have fe : 2*n = fc := by obtain ⟨z,hz⟩ := he; omega
    rw [fe] at eq ⊢
    have sep : ENNReal.ofReal (2.5/fc) ≤ minSep (circlePts S) := by
      change ENNReal.ofReal (2.5/fc) ≤ minSep (S.image _)
      rw [eS,Finset.image_image]; exact hs
    rw [fe] at sc
    have coef := tightened fc hf he S hS sep vals hvals α β eq
    have near := quantitativeNear fc hf he S hS sc vals hvals α β eq 0.008 0.3353 (by norm_num) (by norm_num) coef
    have far := outer fc hf S hS sc vals hvals α β 0.008 0.009116480953 (by norm_num) (by norm_num) (by norm_num) (by norm_num) coef he
    refine discreteCap T (fun i => dualPoly fc S α β ((i.val:ℝ)/N)) ff nn hr ?_ ?_
    · intro i j hj hd
      exact near _ (eS ▸ Finset.mem_image_of_mem _ hj) _ hd
    · intro i hi
      have h := far ((i.val:ℝ)/N) (by
        rw [eS]; intro s hs; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs; exact hi j hj)
      exact h.trans_eq (by norm_num)
where
  mass {N : ℕ} (T : Finset (Fin N)) (h : Fin N → ℂ) :
      l1norm (projT T h) = ∑ t ∈ T, ‖h t‖ := by
    classical
    simp [l1norm, projT, apply_ite norm, Finset.sum_ite_mem]
  fromCert {N : ℕ} (T : Finset (Fin N)) (h q : Fin N → ℂ) (ρ : ℝ)
      (hz : ∑ t, h t * q t = 0)
      (hon : ∀ t ∈ T, h t * q t = (‖h t‖ : ℂ))
      (hoff : ∀ t ∈ Tᶜ, ‖q t‖ ≤ ρ) :
      l1norm (projT T h) ≤ ρ * l1norm (projT Tᶜ h) := by
    classical
    rw [mass, mass]
    have hs := T.sum_add_sum_compl (fun t => h t * q t)
    rw [hz, Finset.sum_congr rfl hon] at hs
    have he := congrArg norm (eq_neg_of_add_eq_zero_left hs)
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _), norm_neg] at he
    rw [he, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => by
      rw [norm_mul, mul_comm ρ]
      exact mul_le_mul_of_nonneg_left (hoff t ht) (norm_nonneg _))
  reduceToInterpolation {N fc : ℕ} (T : Finset (Fin N)) (ρ : ℝ)
      (cert : ∀ v : UnitAddCircle → ℂ, (∀ t ∈ T.image (gridPt N), ‖v t‖ = 1) →
        ∃ c : ℤ → ℂ, (∀ t ∈ T.image (gridPt N), trigPoly fc c t = v t) ∧
          ∀ i ∈ Tᶜ, ‖trigPoly fc c (gridPt N i)‖ ≤ ρ)
      (h : Fin N → ℂ) (hnull : ∀ k : ℤ, |k| ≤ fc → partialFourier h k = 0) :
      l1norm (projT T h) ≤ ρ * l1norm (projT Tᶜ h) := by
    classical
    have inj : Function.Injective (gridPt N) := by
      intro i j hij
      have hn : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
      have mem (t : Fin N) : (t.val : ℝ) / N ∈ Set.Ico 0 (0 + 1 : ℝ) :=
        ⟨by positivity, by simpa using (div_lt_one hn).mpr (by exact_mod_cast t.isLt)⟩
      have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (mem i) (mem j)).mp hij
      apply Fin.ext
      exact_mod_cast (div_left_inj' hn.ne').mp eq
    have moment (k : ℤ) :
        ∑ i, fourier k (gridPt N i) * h i = partialFourier h (-k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm, gridPt, fourier_coe_apply]
      push_cast
      congr 2 <;> ring
    let phase (i : Fin N) : ℂ := if h i = 0 then 1 else (starRingEnd ℂ) (h i) / ↑‖h i‖
    let v (t : UnitAddCircle) := if ht : ∃ i, gridPt N i = t then phase ht.choose else 1
    have pull (i : Fin N) : v (gridPt N i) = phase i := by
      dsimp only [v]
      rw [dif_pos ⟨i,rfl⟩]
      exact congrArg phase (inj (Exists.choose_spec (show ∃ j, gridPt N j = gridPt N i from ⟨i,rfl⟩)))
    have hv (t) (ht : t ∈ T.image (gridPt N)) : ‖v t‖ = 1 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      rw [pull]
      by_cases hi : h i = 0 <;> simp [phase, hi]
    obtain ⟨c,hi,ho⟩ := cert v hv
    let q (i : Fin N) := trigPoly fc c (gridPt N i)
    have paired : ∑ i, q i * h i = 0 := by
      simp only [q,trigPoly,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k hk
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [moment k,hnull (-k) (by simpa using abs_le.mpr (Finset.mem_Icc.mp hk)),mul_zero]
    have inside (i) (ht : i ∈ T) : q i * h i = (‖h i‖ : ℂ) := by
      rw [show q i = phase i from (hi _ (Finset.mem_image_of_mem _ ht)).trans (pull i)]
      by_cases hz : h i = 0
      · simp [hz]
      simp only [phase, if_neg hz, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
      push_cast
      field_simp [hz]
      <;> ring
    apply fromCert T h q ρ (by simpa only [mul_comm] using paired) _ ho
    exact fun i ht => (mul_comm _ _).trans (inside i ht)
  gridSpacing {N : ℕ} (i j : Fin N) (hne : i ≠ j) :
      1 / (N : ℝ) ≤ dist (gridPt N i) (gridPt N j) := by
    classical
    have ordered (a b : Fin N) (hlt : b.val < a.val) :
        1 / (N : ℝ) ≤ dist (gridPt N a) (gridPt N b) := by
      let m := a.val - b.val
      have hm : m < N := lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
      have hmpos : 0 < m := Nat.sub_pos_of_lt hlt
      have ht : 1 ≤ min (m % N) (N - m % N) := by rw [Nat.mod_eq_of_lt hm]; omega
      have d : gridPt N a - gridPt N b = (((m : ℝ) / N * 1 : ℝ) : UnitAddCircle) := by
        rw [gridPt, gridPt, ← QuotientAddGroup.mk_sub, ← sub_div]
        simp [m, Nat.cast_sub hlt.le]
      rw [dist_eq_norm, d, AddCircle.norm_div_natCast, one_mul]
      exact div_le_div_of_nonneg_right (by exact_mod_cast ht) (Nat.cast_nonneg _)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h|h
    · rw [dist_comm]; exact ordered j i h
    · exact ordered i j h
  discreteCap {N fc : ℕ} (T : Finset (Fin N)) (q : Fin N → ℂ)
      (hf : 0 < (fc : ℝ)) (hN : 0 < (N : ℝ)) (ratio : (fc : ℝ)/N ≤ 0.1649)
      (near : ∀ i j, j ∈ T → dist (gridPt N i) (gridPt N j) ≤ 0.1649 / fc →
        ‖q i‖ ≤ 1 - 0.3353 * (fc : ℝ)^2 * dist (gridPt N i) (gridPt N j)^2)
      (far : ∀ i, (∀ j ∈ T, 0.1649 / fc < dist (gridPt N i) (gridPt N j)) →
        ‖q i‖ ≤ 1 - 0.3353 * (0.1649 : ℝ)^2) :
      ∀ i ∈ Tᶜ, ‖q i‖ ≤ 1 - 0.3353 * ((fc : ℝ)/N)^2 := by
    classical
    intro i hi
    by_cases hh : ∃ j ∈ T, dist (gridPt N i) (gridPt N j) ≤ 0.1649 / fc
    · obtain ⟨j,hj,hd⟩ := hh
      have hs := gridSpacing i j (fun e => Finset.mem_compl.mp hi (e ▸ hj))
      have scale : (fc : ℝ)/N ≤ fc * dist (gridPt N i) (gridPt N j) := by
        simpa only [one_div, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hs hf.le
      have sq := pow_le_pow_left₀ (div_nonneg hf.le hN.le) scale 2
      linarith only [near i j hj hd,sq]
    · push Not at hh
      linarith only [far i hh, pow_le_pow_left₀ (div_nonneg hf.le hN.le) ratio 2]
  kernelCert (N fc : ℕ) (hfc : 128 ≤ fc) (T : Finset (Fin N))
      (hsep : ENNReal.ofReal (2 / fc) ≤ minSep (T.image (gridPt N)))
      (v : UnitAddCircle → ℂ) (hv : ∀ t ∈ T.image (gridPt N), ‖v t‖ = 1) {ρ : ℝ}
      (bound : ∀ (n : ℕ), 128 ≤ 2*n → 2*n ≤ fc → fc ≤ 2*n+1 →
        ∀ (S : Finset ℝ), (∀ y ∈ S, 0 ≤ y ∧ y < 1) →
        S = T.image (fun i => (i.val:ℝ)/N) →
        ∀ vals : ℝ → ℂ, (∀ y ∈ S, ‖vals y‖ = 1) → ∀ α β,
        IsInterpCoeff (2*n) S vals α β →
        ENNReal.ofReal (1/(((2*n:ℕ):ℝ)/2+1)) ≤ minSep (circlePts S) →
        ∀ i ∈ Tᶜ, ‖dualPoly (2*n) S α β ((i.val:ℝ)/N)‖ ≤ ρ) :
      ∃ c : ℤ → ℂ, (∀ t ∈ T.image (gridPt N), trigPoly fc c t = v t) ∧
        ∀ i ∈ Tᶜ, ‖trigPoly fc c (gridPt N i)‖ ≤ ρ := by
    classical
    -- Use the real representatives and spectrum underlying SuperResolution.fullBandCertificate.
    have derive (c : ℤ → ℂ) (x : ℝ) :
        HasDerivAt (fun y : ℝ => trigPoly fc c y)
          (trigPoly fc (fun k => c k * (2 * Real.pi * Complex.I * k)) x) x := by
      apply HasDerivAt.fun_sum
      intro k _
      simpa only [Complex.ofReal_one, div_one, mul_assoc] using
        (hasDerivAt_fourier 1 k x).const_mul (c k)
    have combine (S : Finset ℝ) (a b : ℤ → ℂ) (α β : ℝ → ℂ) :
        ∃ c : ℤ → ℂ, ∀ x : UnitAddCircle, trigPoly fc c x =
          ∑ s ∈ S, (α s * trigPoly fc a (x-(s : UnitAddCircle)) + β s * trigPoly fc b (x-(s : UnitAddCircle))) := by
      let phase := fun (k : ℤ) (s : UnitAddCircle) => fourier k (-s)
      have shift (k : ℤ) (s x : UnitAddCircle) :
          fourier k (x-(s : UnitAddCircle)) = phase k s * fourier k x := by
        simp only [phase,fourier_apply,sub_eq_add_neg,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
        ring
      refine ⟨fun k => ∑ s ∈ S, (α s * a k + β s * b k) * phase k s, ?_⟩
      intro x
      unfold trigPoly
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, shift]
      apply Finset.sum_congr rfl
      intro k _
      ring
    let n := fc/2
    have nlo : 128 ≤ 2*n := by dsimp [n]; omega
    have ncut : 2*n ≤ fc := by dsimp [n]; omega
    have next : fc ≤ 2*n+1 := by dsimp [n]; omega
    let rep (i : Fin N) := (i.val:ℝ)/N
    let S := T.image rep
    have hS (y : ℝ) (hy : y ∈ S) : 0 ≤ y ∧ y < 1 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      have nn : (0:ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
      exact ⟨div_nonneg (Nat.cast_nonneg _) nn.le,(div_lt_one nn).mpr (by exact_mod_cast i.isLt)⟩
    have eS : circlePts S = T.image (gridPt N) := by rw [circlePts,show S = T.image rep from rfl,Finset.image_image]; rfl
    have hf : 0 < (fc:ℝ) := by exact_mod_cast (show 0 < fc by omega)
    have sc : ENNReal.ofReal (1/(((2*n:ℕ):ℝ)/2+1)) ≤ minSep (circlePts S) := by
      rw [eS]
      apply le_trans (ENNReal.ofReal_le_ofReal ?_) hsep
      apply (div_le_div_iff₀ (by positivity) hf).2
      have e : (fc:ℝ) ≤ 2*(n:ℝ)+1 := by exact_mod_cast next
      push_cast
      linarith
    let vals (y : ℝ) := v (y : UnitAddCircle)
    have hvals (s : ℝ) (hs : s ∈ S) : ‖vals s‖ = 1 := by
      apply hv
      rw [← eS]
      exact Finset.mem_image_of_mem _ hs
    have even : Even (2*n) := ⟨n,by omega⟩
    obtain ⟨α,β,interp,_⟩ := SuperResolution.scaledCoefficients (2*n) nlo even S hS sc vals hvals
    obtain ⟨a,ha⟩ := AetherEvenKernel.spectrum fc n ncut
    let b (k : ℤ) := a k * (2 * Real.pi * Complex.I * k)
    have db (x : ℝ) : trigPoly fc b x = ((deriv (kernel (2*n)) x : ℝ):ℂ) := by
      have d := derive a x
      have E : (fun y : ℝ => trigPoly fc a y) = (fun y : ℝ => ((kernel (2*n) y : ℝ):ℂ)) := funext ha
      have re : kernel (2*n) = Complex.re ∘ (fun y : ℝ => trigPoly fc a y) := by
        funext y
        simp [ha,Function.comp_def]
      have h : DifferentiableAt ℝ (kernel (2*n)) x := by
        rw [re]; exact Complex.differentiable_re.differentiableAt.comp x d.differentiableAt
      rw [E] at d
      exact d.unique h.hasDerivAt.ofReal_comp
    obtain ⟨c,hc⟩ := combine S a b α β
    have agrees (x : ℝ) : trigPoly fc c x = dualPoly (2*n) S α β x := by
      rw [hc]
      unfold dualPoly
      apply Finset.sum_congr rfl
      intro y hy
      rw [← ha (x-y),← db (x-y),AddCircle.coe_sub]
    refine ⟨c,?_,?_⟩
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact (agrees (rep i)).trans (interp _ (Finset.mem_image_of_mem _ hi)).1
    · intro i hi
      exact (congrArg norm (agrees (rep i))).le.trans (bound n nlo ncut next S hS rfl vals hvals α β interp sc i hi)
  quantitativeNear (fc : ℕ) (hfc : 128 ≤ fc) (hev : Even fc)
      (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1)
      (hsep : ENNReal.ofReal (1 / ((fc:ℝ)/2+1)) ≤ minSep (circlePts T))
      (v : ℝ → ℂ) (hv : ∀ t ∈ T, ‖v t‖ = 1) (α β : ℝ → ℂ) (hαβ : IsInterpCoeff fc T v α β)
      (b g : ℝ) (hb : 0 ≤ b) (bendBudget : 1.009*1.1 + 0.008824*4 + 0.6 + 60*b < 3-2*g)
      (coeff : ∀ t ∈ T, ‖α t-v t‖ ≤ 0.008824 ∧ ((fc:ℝ)/2+1)*‖β t‖ ≤ b) :
      ∀ τ ∈ T, ∀ t : ℝ, dist (t : UnitAddCircle) (τ : UnitAddCircle) ≤ 0.1649 / fc →
        ‖dualPoly fc T α β t‖ ≤ 1 - g * (fc : ℝ) ^ 2 * dist (t : UnitAddCircle) (τ : UnitAddCircle) ^ 2 := by
    classical
    have hf : (0 : ℝ) < fc := by exact_mod_cast (show 0 < fc by omega)
    intro τ hτ t h1
    let u : ℝ := t - (round (t - τ) : ℤ)
    have lift_dist : |u - τ| = dist (t : UnitAddCircle) (τ : UnitAddCircle) := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
      congr 1
      dsimp [u]
      ring
    have kernel_period := AetherNearSpike.periodicKernel fc hev
    have deriv_period : Function.Periodic (deriv (kernel fc)) 1 := by
      intro x
      rw [← deriv_comp_add_const]
      exact congrArg (fun f : ℝ → ℝ => deriv f x) (funext kernel_period)
    have q_period : Function.Periodic (dualPoly fc T α β) 1 := by
      intro x
      simp only [dualPoly, show ∀ s : ℝ, x + 1 - s = (x - s) + 1 by intro s; ring,
        kernel_period _, deriv_period _]
    have lift_value : dualPoly fc T α β u = dualPoly fc T α β t := by
      simpa [u] using q_period.sub_int_mul_eq (x := t) (round (t - τ))
    rw [← lift_value, ← lift_dist]
    have hle := lift_dist.le.trans h1
    by_cases eq : u = τ
    · simp [eq,(hαβ τ hτ).1,hv τ hτ]
    have h0 := abs_pos.mpr (sub_ne_zero.mpr eq)
    have near : 0 < |u - τ| ∧ |u - τ| ≤ 0.1649 / fc := ⟨h0, hle⟩
    obtain ⟨n, hn⟩ := hev
    have ks := (kernelFacts fc n hn).1
    have kd2 := ks.deriv' (n := (2:ℕ))
    have kdiff := ks.differentiable (by norm_num)
    have kdiff' := kd2.differentiable (by norm_num)
    have dq (x : ℝ) : HasDerivAt (dualPoly fc T α β) (dualPolyDeriv fc T α β x) x := by
      apply HasDerivAt.fun_sum
      intro s hs
      exact (((kdiff (x-s)).hasDerivAt.comp_sub_const x s).ofReal_comp.const_mul (α s)).add
        ((((kdiff' (x-s)).hasDerivAt.comp_sub_const x s).ofReal_comp.const_mul (β s)))
    let q := dualPoly fc T α β
    let d := dualPolyDeriv fc T α β
    let w := q u
    have small := (le_div_iff₀ hf).mp near.2
    have sq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg (u-τ)) hf.le) small 2
    rw [mul_pow,sq_abs] at sq
    by_cases hw : w = 0
    · change ‖w‖ ≤ _
      rw [hw,norm_zero,sq_abs]
      have gg : g ≤ 1 := by linarith only [hb,bendBudget]
      linarith only [sq,mul_le_mul_of_nonneg_right gg (mul_nonneg (sq_nonneg (fc:ℝ)) (sq_nonneg (u-τ)))]
    have wp : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let k := 3 * (fc : ℝ)^2
    let c := inner ℝ w (v τ)
    let B := k * (c - ‖w‖) + (2*g)*(fc:ℝ)^2*‖w‖
    let F := fun x : ℝ => inner ℝ w (q x) + B * (x-τ)^2/2
    have Fd (x : ℝ) : HasDerivAt F (inner ℝ w (d x) + B * (x-τ)) x := by
      have hi := (hasDerivAt_const x w).inner ℝ (dq x)
      have hp := (((((hasDerivAt_id x).sub_const τ).pow 2).const_mul B).div_const 2)
      apply (hi.add hp).congr_deriv
      simp [d]
      ring
    have stationary : HasDerivAt F 0 τ := by
      simpa [d,(hαβ τ hτ).2] using Fd τ
    have Fdiff (x : ℝ) := (Fd x).differentiableAt
    have Fpeak : F τ = c := by simp [F,q,c,(hαβ τ hτ).1]
    let r : ℝ := 0.1649 / fc
    let I := Set.Ioo (τ - r) (τ + r)
    have hr : 0 < r := by dsimp [r]; positivity
    have inside : τ ∈ I := ⟨by linarith only [hr], by linarith only [hr]⟩
    have limit := abs_le.mp near.2
    change -r ≤ u - τ ∧ u - τ ≤ r at limit
    suffices bend : ∀ x ∈ I, deriv (deriv F) x < 0 by
      let J := Set.Icc (τ-r) (τ+r)
      have cu : u ∈ J := ⟨by linarith only [limit.1],by linarith only [limit.2]⟩
      have ct : τ ∈ J := ⟨inside.1.le,inside.2.le⟩
      have conc : StrictConcaveOn ℝ J F := strictConcaveOn_of_deriv2_neg (convex_Icc ..)
        (fun x _ => (Fdiff x).continuousAt.continuousWithinAt)
        (fun x hx => bend x (by simpa only [J,interior_Icc] using hx))
      have dec : F u < F τ := by
        rcases lt_trichotomy u τ with h | h | h
        · have h' := conc.lt_slope_of_hasDerivAt cu ct h stationary
          rw [slope_def_field] at h'
          exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr h)).mp h')
        · exact False.elim (by simpa [h] using near.1)
        · have h' := conc.slope_lt_of_hasDerivAt ct cu h stationary
          rw [slope_def_field] at h'
          exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ (sub_pos.mpr h)).mp h')
      rw [Fpeak] at dec
      change ‖w‖ ≤ _
      rw [sq_abs]
      change inner ℝ w w + B * (u-τ)^2/2 < c at dec
      rw [real_inner_self_eq_norm_sq] at dec
      have hc : c ≤ ‖w‖ := by simpa [c,hv τ hτ] using real_inner_le_norm w (v τ)
      have hsmall := (le_div_iff₀ hf).mp near.2
      have hab := pow_le_pow_left₀ (mul_nonneg (abs_nonneg (u-τ)) hf.le) hsmall 2
      rw [mul_pow,sq_abs] at hab
      have hk : 0 ≤ 1-k*(u-τ)^2/2 := by dsimp [k]; linarith only [hab]
      dsimp [B] at dec
      apply le_of_lt
      apply lt_of_mul_lt_mul_left (a := ‖w‖) _ (norm_nonneg w)
      linarith only [dec,mul_nonneg (sub_nonneg.mpr hc) hk]
    intro x hx
    let dd := fun y => ∑ s ∈ T, (α s * ((deriv (deriv (kernel fc)) (y-s) : ℝ) : ℂ) +
      β s * ((deriv (deriv (deriv (kernel fc))) (y-s) : ℝ) : ℂ))
    have dder : HasDerivAt d (dd x) x := by
      apply HasDerivAt.fun_sum
      intro s hs
      exact (((kdiff' (x-s)).hasDerivAt.comp_sub_const x s).ofReal_comp.const_mul (α s)).add
        (((kd2.differentiable_deriv_two (x-s)).hasDerivAt.comp_sub_const x s).ofReal_comp.const_mul (β s))
    have Feq : deriv F = fun y => inner ℝ w (d y) + B * (y-τ) := funext fun y => (Fd y).deriv
    rw [Feq]
    have hh := ((hasDerivAt_const x w).inner ℝ dder).add (((hasDerivAt_id x).sub_const τ).const_mul B)
    apply lt_of_eq_of_lt hh.deriv
    suffices env : ‖dd x + k • v τ‖ < k - (2*g)*(fc:ℝ)^2 by
      have hi := (real_inner_le_norm w (dd x + k • v τ)).trans_lt (mul_lt_mul_of_pos_left env wp)
      rw [inner_add_right, real_inner_smul_right] at hi
      change inner ℝ w (dd x) + k*c < _ at hi
      simp only [inner_zero_left,add_zero,mul_one,B]
      linarith only [hi]
    let f : ℝ := fc
    let J := fun s => deriv (deriv (kernel fc)) (x-s)
    let L := fun s => deriv (deriv (deriv (kernel fc))) (x-s)
    let A := fun s => α s * (J s : ℂ) + β s * (L s : ℂ)
    have beta (s) (hs : s ∈ T) : ‖β s‖ ≤ (2*b)/f := by
      apply (le_div_iff₀ hf).mpr
      linarith only [(coeff s hs).2,norm_nonneg (β s)]
    have alpha (s) (hs : s ∈ T) : ‖α s‖ ≤ 1.009 := by
      have h := norm_sub_norm_le (α s) (v s)
      rw [hv s hs] at h
      linarith only [h,(coeff s hs).1]
    change τ - 0.1649/f < x ∧ x < τ + 0.1649/f at hx
    have hz : |x-τ| < 0.1649/f := abs_lt.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    obtain ⟨jc,j0,l0⟩ := AetherNearSpike.centerBounds fc hfc n hn (x-τ) hz
    obtain ⟨sj,sl⟩ := AetherNearSpike.remoteBounds fc hfc ⟨n,hn⟩ ks T hT hsep τ hτ x hz
    change |J τ + k| ≤ _ at jc
    change |J τ| ≤ _ at j0
    change |L τ| ≤ _ at l0
    change ∑ s ∈ T.erase τ, |J s| ≤ _ at sj
    change ∑ s ∈ T.erase τ, |L s| ≤ _ at sl
    have eα := (coeff τ hτ).1
    have eτ := hv τ hτ
    change ‖(∑ s ∈ T, A s) + k • v τ‖ < k - (2*g)*f^2
    clear * - A f b g bendBudget hb alpha beta jc j0 l0 sj sl hf hτ eα eτ
    clear_value J L
    have lifted (b : ℂ) (y : ℝ) : ‖b * (y : ℂ)‖ = ‖b‖ * |y| := by simp
    have tail : ‖∑ s ∈ T.erase τ, A s‖ ≤ 1.009*(1.1*f^2) + ((2*b)/f)*(8*f^3) := calc
      _ ≤ ∑ s ∈ T.erase τ, ‖A s‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ T.erase τ, (1.009*|J s| + ((2*b)/f)*|L s|) := by
        apply Finset.sum_le_sum
        intro s hs
        apply (norm_add_le _ _).trans
        rw [lifted,lifted]
        exact add_le_add (mul_le_mul_of_nonneg_right (alpha s (Finset.mem_of_mem_erase hs)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (beta s (Finset.mem_of_mem_erase hs)) (abs_nonneg _))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        gcongr
    have central : ‖A τ + k • v τ‖ ≤ 0.008824*(4*f^2) + ((2*b)/f)*(22*f^3) + 0.6*f^2 := by
      have id : A τ + k • v τ =
          ((α τ-v τ)*(J τ : ℂ) + β τ*(L τ : ℂ)) + v τ*((J τ+k : ℝ) : ℂ) := by
        simp only [A, Complex.real_smul, Complex.ofReal_add]
        ring
      rw [id]
      apply (norm_add_le _ _).trans
      apply add_le_add
      · apply (norm_add_le _ _).trans
        rw [lifted,lifted]
        exact add_le_add (mul_le_mul eα j0 (abs_nonneg _) (by norm_num))
          (mul_le_mul (beta τ hτ) l0 (abs_nonneg _) (by positivity))
      · rw [lifted,eτ,one_mul]
        exact jc
    change ‖(∑ s ∈ T, A s) + k • v τ‖ < k - (2*g)*f^2
    rw [← Finset.sum_erase_add _ _ hτ, add_assoc]
    apply (norm_add_le _ _).trans_lt
    apply (add_le_add tail central).trans_lt
    change _ < 3*f^2 - (2*g)*f^2
    have fp : 0 < f := hf
    clear * - fp bendBudget
    field_simp [fp.ne']
    linarith only [bendBudget]
  outer (fc : ℕ) (hfc : 128 ≤ fc) (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1)
    (hsep2 : ENNReal.ofReal (1 / ((fc:ℝ)/2+1)) ≤ minSep (circlePts T))
    (v : ℝ → ℂ) (hv : ∀ t ∈ T, ‖v t‖ = 1) (α β : ℝ → ℂ)
    (b slack : ℝ) (hb : 0 ≤ b) (hu : b ≤ 0.01647)
    (margin : slack ≤ (0.01647-b)*13.2*0.08245) (farBudget : slack ≤ 0.009117480953)
    (coeff : ∀ t ∈ T, ‖α t - v t‖ ≤ 0.008824 ∧ ((fc:ℝ)/2+1)*‖β t‖ ≤ b) (hev : Even fc) (t : ℝ)
    (ht : ∀ τ ∈ T, 0.1649 / fc < dist (t : UnitAddCircle) (τ : UnitAddCircle)) :
    ‖dualPoly fc T α β t‖ ≤ 0.999999 - slack := by
    classical
    have hf : (0 : ℝ) < fc := by exact_mod_cast (show 0 < fc by omega)
    by_cases empty : T = ∅
    · simp only [empty,dualPoly,Finset.sum_empty,norm_zero]; linarith only [farBudget]
    obtain ⟨τ,hτ⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨n, hn⟩ := hev
    let m : ℝ := (fc:ℝ)/2+1
    have mm : 0 < m := by dsimp [m]; positivity
    let centered (x : ℝ) := x - (round x : ℤ)
    have circle_dist_eq_centered (i j : ℝ) :
        dist (i : UnitAddCircle) (j : UnitAddCircle) = |centered (i-j)| := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
      simp [centered]

    let x := fun s : ℝ => m*centered (s-t)
    have sepX (i : ℝ) (hi : i ∈ T) (j : ℝ) (hj : j ∈ T) (hne : i ≠ j) :
        1 ≤ |x i-x j| := by
      have h := centeredSeparation T hT _ hsep2 t i j hi hj hne
      have msep : 1 ≤ m*(1/m) := by rw [mul_one_div_cancel mm.ne']
      exact msep.trans (by simpa [x, ← mul_sub, abs_mul, abs_of_pos mm] using
        mul_le_mul_of_nonneg_left h mm.le)
    have mm65 : 65 ≤ m := by dsimp [m]; linarith only [show (128:ℝ) ≤ fc by exact_mod_cast hfc]
    let H (x : ℝ) := kernel fc (m⁻¹*x)
    let A (y : ℝ) := Real.sin (Real.pi*y)^4
    let F (y : ℝ) := m*Real.sin ((Real.pi/m)*y)
    let G (y : ℝ) := Real.pi*Real.cos ((Real.pi/m)*y)
    let B (y : ℝ) := 1/F y^4
    obtain ⟨Fder,Hprod⟩ := kernelForm fc m rfl mm
    let p : ℝ := 22/7
    let W (s : ℝ) := 1.0089*|H (abs (x s))| + b*|deriv H (abs (x s))|
    have weighted : ‖dualPoly fc T α β t‖ ≤ ∑ s ∈ T, W s := by
      unfold dualPoly
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro s hs
      have cc := coeff s hs
      have ca : ‖α s‖ ≤ 1.0089 := by
        have hh := norm_sub_le (α s-v s) (-v s)
        rw [sub_neg_eq_add,sub_add_cancel,norm_neg,hv s hs] at hh
        linarith only [hh,cc.1]
      have cb : m * ‖β s‖ ≤ b := cc.2
      obtain ⟨per,dp,oddD⟩ := kernelSym fc ⟨n,hn⟩
      have liftAbs := liftCentered m mm t s
      have a := liftAbs _ per (by intro y; simp [kernel,mul_neg,Real.sin_neg])
      have b := liftAbs _ dp (fun y => by rw [oddD,abs_neg])
      change |kernel fc (t-s)| = |kernel fc (m⁻¹*abs (x s))| at a
      change |deriv (kernel fc) (t-s)| = |deriv (kernel fc) (m⁻¹*abs (x s))| at b
      have dr := deriv_comp_mul_left m⁻¹ (kernel fc) (abs (x s))
      change deriv H (abs (x s)) = m⁻¹*deriv (kernel fc) (m⁻¹*abs (x s)) at dr
      have scale : |deriv (kernel fc) (t-s)| = m * |deriv H (abs (x s))| := by
        rw [dr,abs_mul,abs_inv,abs_of_pos mm,b,mul_inv_cancel_left₀ mm.ne']
      apply (norm_add_le _ _).trans
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,a,scale,W,H]
      rw [← mul_assoc, mul_comm (‖β s‖) m]
      exact add_le_add (mul_le_mul_of_nonneg_right ca (abs_nonneg _))
        (mul_le_mul_of_nonneg_right cb (abs_nonneg _))
    have rangeX (s : ℝ) : |x s| ≤ m/2 := by
      rw [show |x s| = m*|centered (s-t)| by simp [x,abs_mul,abs_of_pos mm]]
      dsimp [centered]
      linarith only [mul_le_mul_of_nonneg_left (abs_sub_round (s-t)) mm.le]
    have termBound (s X L S C : ℝ) (hX : 0 < X) (hx : X ≤ |x s|)
        (hL : 0 < L) (hl : L ≤ F (abs (x s)))
        (hs : |Real.sin (Real.pi*abs (x s))| ≤ S)
        (hc : |Real.cos (Real.pi*abs (x s))| ≤ C) :
        W s ≤ (1.009*S^4+0.01647*(4*p*S^3*C+4*S^4/X))/L^4 := by
      have b := AetherAway.envelopeAux m H mm Fder @Hprod hX hx (rangeX s) hL hl hs hc
      calc W s ≤ 1.009*|H (abs (x s))| + 0.01647*|deriv H (abs (x s))| := by
             dsimp only [W]
             exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)) (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
           _ ≤ 1.009*(S^4/L^4)+0.01647*((4*p*S^3*C+4*S^4/X)/L^4) :=
             add_le_add (mul_le_mul_of_nonneg_left b.1 (by norm_num))
               (mul_le_mul_of_nonneg_left b.2 (by norm_num))
           _ = _ := by ring
    have simple (s X L : ℝ) (hX : 0 < X) (hx : X ≤ |x s|)
        (hL : 0 < L) (hl : L ≤ F (abs (x s))) :
        W s ≤ (1.009+0.01647*(4*p+4/X))/L^4 := by
      simpa using termBound s X L 1 1 hX hx hL hl (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    have chord (s : ℝ) (hx : 0.01 ≤ |x s|) : 2*|x s| ≤ F (abs (x s)) := by
      simpa only [F,div_mul_eq_mul_div] using
        (AetherAway.den_lower m (abs (x s)) 0.01 mm65 (by norm_num) (by norm_num) hx (rangeX s)).2
    have rowBudget := AetherAway.rowBudgetAux T x W F sepX simple chord
    have denFirst := denFirstAux x m mm65 rangeX
    let major (d : ℝ) := (1.009+0.01647*(4*p+4/d))/(3.1*d)^4
    have broad (s d : ℝ) (hd : 0 < d) (hu : d ≤ 4) (hs : d ≤ |x s|) :
        W s ≤ major d := simple _ _ _ hd hs (by positivity) (denFirst _ _ hd hu hs)
    let tailSum (d : ℝ) := (1.009+0.01647*(4*p+4/(d+3)))/16*
      (1/(d+3)^4+1/(3*(d+3)^3))
    have remoteSum (U : Finset ℝ) (hU : U ⊆ T) (d K : ℝ) (hd : 0.5 ≤ d) (hu : d ≤ 1)
        (hk : 0 ≤ K) (low : ∀ s ∈ U, d ≤ |x s|) (first : ∀ s ∈ U, W s ≤ K) :
        ∑ s ∈ U, W s ≤ 2*(K+major (d+1)+major (d+2)+tailSum d) := by
      exact packed T x W F sepX simple chord major (fun d hd => by dsimp [major,p]; positivity)
        broad U hU d K hd (by linarith only [hu]) hk low first
    let side (d : ℝ) := (1.009*0.708^4+0.01647*(4*p*0.708^3+4*0.708^4/d))/(3.1*d)^4
    have sideBound (s : ℝ) (d : ℝ) (hd : 0.75 ≤ d) (hu : d ≤ 1) (hx : d ≤ |x s|) :
        W s ≤ max (side d) (major 1.25) := by
      by_cases h : 1.25 ≤ |x s|
      · exact (broad _ _ (by norm_num) (by norm_num) h).trans (le_max_right _ _)
      have angle : |Real.pi*abs (x s)-Real.pi| ≤ Real.pi/4 := by
        apply abs_le.mpr
        constructor <;> linarith only [mul_le_mul_of_nonneg_left (hd.trans hx) Real.pi_pos.le,
          mul_le_mul_of_nonneg_left (le_of_not_ge h) Real.pi_pos.le]
      have sb := AetherAway.window _ angle
      have dp : 0 < d := by linarith only [hd]
      apply le_trans _ (le_max_left _ _)
      simpa [side] using termBound s d (3.1*d) 0.708 1 dp hx (by positivity)
        (denFirst s d dp (by linarith only [hu]) hx) sb (Real.abs_cos_le_one _)
    obtain ⟨i,hi,least⟩ := Finset.exists_min_image T (fun s => abs (x s)) ⟨τ,hτ⟩
    by_cases far : 0.45 ≤ |x i|
    · have low (s : ℝ) (hs : s ∈ T) := far.trans (least s hs)
      apply le_trans _ (show (0.98:ℝ) ≤ 0.999999-slack by linarith only [farBudget])
      apply le_of_lt
      exact weighted.trans_lt ((rowBudget T (fun _ h => h) 0.45 (major 0.45)
        (by norm_num) (by dsimp [major,p]; positivity) low
        (fun s hs => broad s _ (by norm_num) (by norm_num) (low s hs))).trans_lt (by norm_num [major,p]))
    have remote (s : ℝ) (hs : s ∈ T.erase i) : 1 - |x i| ≤ |x s| := by
      have b := sepX s (Finset.mem_of_mem_erase hs) i hi (Finset.ne_of_mem_erase hs)
      linarith only [b,abs_sub (x s) (x i)]
    let u := abs (x i)
    have upos : 0.08245 ≤ u := by
      have h := ht i hi
      rw [dist_comm,circle_dist_eq_centered] at h
      have eq : u = m*abs (centered (i-t)) := by simp [u,x,abs_mul,abs_of_pos mm]
      rw [eq]
      have hd := (div_lt_iff₀ hf).mp h
      dsimp only [m]
      linarith only [hd,abs_nonneg (centered (i-t))]
    have um : u ≤ m/2 := rangeX i
    have mid : m = (n:ℝ)+1 := by dsimp [m]; rw [hn]; push_cast; ring
    have ht0 : 0 < m⁻¹*u := by apply mul_pos (inv_pos.mpr mm); linarith only [upos]
    have ht1 : |m⁻¹*u| < 1 := by
      rw [abs_of_pos ht0,inv_mul_eq_div]
      exact (div_lt_one mm).mpr (by linarith only [um,mm])
    have sl : |deriv H u| ≤ 13.2*u := by
      have b := AetherAway.center_slope hn ht1
      change |deriv (kernel fc) (m⁻¹*u)| ≤ 13.2*((n:ℝ)+1)^2*abs (m⁻¹*u) at b
      rw [← mid,abs_of_pos ht0] at b
      change |deriv (fun y => kernel fc (m⁻¹*y)) u| ≤ _
      rw [deriv_comp_mul_left,smul_eq_mul,abs_mul,abs_inv,abs_of_pos mm]
      apply (mul_le_mul_of_nonneg_left b (inv_nonneg.mpr mm.le)).trans_eq
      field_simp
    have peak (l h a k : ℝ) (hl : l ≤ u) (hh : u ≤ h) (hhalf : h ≤ 1/2)
        (ha : 0 ≤ a) (a2 : a*h^2 ≤ 1) (hcoef : a+0.0004+0.82*h^2 ≤ 1.6447)
        (hk : k ≤ 4*a-6*a^2*h^2) (kp : 0 ≤ k) (decr : 0.01647*13.2 ≤ 1.009*k*(2*l)) :
        W i + (slack+0.000001) ≤ 1.009*(1-k*l^2)+0.01647*13.2*l := by
      have pu : 0 < u := by linarith only [upos]
      have dp := AetherAway.polynomial_drop mm65 pu hh hhalf ha a2 hcoef hk
      have nozero : F u ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 3.1*u)
        (denFirst i u pu (by linarith only [hh,hhalf]) le_rfl)).ne'
      have eq : H u = (A*B) u := (Hprod nozero).eq_of_nhds
      have hval : |H u| ≤ 1-k*u^2 := by
        rw [eq,Pi.mul_apply]
        rw [abs_of_nonneg (show 0 ≤ A u*B u by dsimp [A,B]; positivity)]
        dsimp only [A,B,F]
        rw [← div_eq_mul_one_div, div_mul_eq_mul_div, ← div_pow]
        exact dp
      have val := add_le_add (mul_le_mul_of_nonneg_left hval (by norm_num : (0:ℝ) ≤ 1.0089))
        (mul_le_mul_of_nonneg_left sl hb)
      change W i ≤ _ at val
      have hhpos : 0 ≤ u := le_trans (by norm_num) upos
      have usq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hhpos hh 2) kp
      have ksq := mul_le_mul_of_nonneg_right hk (sq_nonneg h)
      have extra : 1/3 ≤ 1-k*u^2 := by
        linarith only [usq,ksq,sq_nonneg (3*a*h^2-1)]
      have dd : 0 ≤ 1.009*k*(u+l)-0.01647*13.2 := by
        linarith only [decr,mul_nonneg kp (sub_nonneg.mpr hl)]
      linarith only [val,extra,margin,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr upos),mul_nonneg dd (sub_nonneg.mpr hl)]
    have finish (h K P : ℝ) (hh : u ≤ h) (dh : 0.5 ≤ 1-h) (hu : 1-h ≤ 1)
        (hk : 0 ≤ K) (center : W i + (slack+0.000001) ≤ P)
        (first : ∀ s, 1-h ≤ |x s| → W s ≤ K)
        (budget : P+2*(K+major (1-h+1)+major (1-h+2)+tailSum (1-h)) < 1) :
        ‖dualPoly fc T α β t‖ ≤ 0.999999 - slack := by
      have low (s : ℝ) (hs : s ∈ T.erase i) : 1-h ≤ |x s| := by
        have b := remote s hs
        change 1-u ≤ _ at b
        linarith only [hh,b]
      have rr := remoteSum (T.erase i) (Finset.erase_subset _ _) (1-h) K dh hu hk low
        (fun s hs => first s (low s hs))
      rw [← Finset.sum_erase_add _ W hi] at weighted
      linarith only [weighted,rr,center,budget]
    exact AetherAway.casesAux u (W i + (slack+0.000001)) W x _ upos far peak finish sideBound broad

  tightened (fc : ℕ) (hfc : 128 ≤ fc) (hev : Even fc)
    (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1)
    (hsep : ENNReal.ofReal (2.5 / fc) ≤ minSep (circlePts T))
    (v : ℝ → ℂ) (hv : ∀ t ∈ T, ‖v t‖ = 1) (α β : ℝ → ℂ) (hαβ : IsInterpCoeff fc T v α β) :
    ∀ t ∈ T, ‖α t - v t‖ ≤ 0.008824 ∧ ((fc:ℝ)/2+1)*‖β t‖ ≤ 0.008 := by
    classical
    have hf : (0 : ℝ) < fc := by exact_mod_cast (show 0 < fc by omega)
    have sep2 : ENNReal.ofReal (2 / fc) ≤ minSep (circlePts T) :=
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num) hf.le)).trans hsep
    have weak := SuperResolution.aetherAnyCoefficients fc hfc hev T hT (le_trans (ENNReal.ofReal_le_ofReal ((div_le_div_iff₀ (by positivity) hf).mpr (by linarith))) sep2) v hv α β hαβ
    have ke : (fun s : ℝ => kernel fc (-s)) = kernel fc := by
      funext s
      simp [kernel, mul_neg, Real.sin_neg]
    have kd : deriv (kernel fc) 0 = 0 := by
      have hd := deriv_comp_neg (kernel fc) (0 : ℝ)
      rw [ke, neg_zero] at hd
      linarith only [hd]
    obtain ⟨n, hn⟩ := hev
    have curvature := (kernelFacts fc n hn).2
    intro t ht
    refine ⟨(weak t ht).1,?_⟩
    let m : ℝ := (fc:ℝ)/2+1
    have mm : 0 < m := by dsimp [m]; positivity
    let centered (x : ℝ) := x - (round x : ℤ)
    let x := fun s : ℝ => m*centered (s-t)
    have sepX (i : ℝ) (hi : i ∈ T) (j : ℝ) (hj : j ∈ T) (hne : i ≠ j) :
        1.25 ≤ |x i-x j| := by
      have h := centeredSeparation T hT _ hsep t i j hi hj hne
      have msep : 1.25 ≤ m*(2.5/fc) := by dsimp [m]; field_simp; linarith
      exact msep.trans (by simpa [x, ← mul_sub, abs_mul, abs_of_pos mm] using
        mul_le_mul_of_nonneg_left h mm.le)
    have mm65 : 65 ≤ m := by dsimp [m]; linarith only [show (128:ℝ) ≤ fc by exact_mod_cast hfc]
    let H (x : ℝ) := kernel fc (m⁻¹*x)
    let A (y : ℝ) := Real.sin (Real.pi*y)^4
    let F (y : ℝ) := m*Real.sin ((Real.pi/m)*y)
    let G (y : ℝ) := Real.pi*Real.cos ((Real.pi/m)*y)
    let B (y : ℝ) := 1/F y^4
    obtain ⟨Fder,Hprod⟩ := kernelForm fc m rfl mm
    let p : ℝ := 22/7
    have diag : 12.92*m^2 ≤ |deriv (deriv (kernel fc)) 0| := by
      clear * - curvature mm65
      have ef : (fc:ℝ) = 2*(m-1) := by dsimp [m]; ring
      have p2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) Real.pi_gt_d2.le 2
      have m2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 65) mm65 2
      have ms := mul_le_mul_of_nonneg_left p2 (show 0 ≤ m^2-1 by linarith only [m2])
      rw [curvature,ef]
      exact le_trans (by linarith only [ms,m2]) (neg_le_abs _)
    have rangeX (s : ℝ) : |x s| ≤ m/2 := by
      rw [show |x s| = m*|centered (s-t)| by simp [x,abs_mul,abs_of_pos mm]]
      dsimp [centered]
      linarith only [mul_le_mul_of_nonneg_left (abs_sub_round (s-t)) mm.le]
    have rescale (x : ℝ) :
        deriv H x = m⁻¹*deriv (kernel fc) (m⁻¹*x) ∧
        deriv (deriv H) x = m⁻¹^2*deriv (deriv (kernel fc)) (m⁻¹*x) := by
      have d : deriv H = fun y => m⁻¹*deriv (kernel fc) (m⁻¹*y) :=
        funext (deriv_comp_mul_left m⁻¹ (kernel fc))
      refine ⟨congrFun d x, ?_⟩
      rw [d, deriv_const_mul_field, deriv_comp_mul_left]
      change m⁻¹*(m⁻¹*_) = _
      ring
    obtain ⟨per,dp,oddD⟩ := kernelSym fc ⟨n,hn⟩
    have liftAbs := liftCentered m mm t
    have pp : Function.Periodic (deriv (deriv (kernel fc))) 1 := by
      intro y
      rw [← deriv_comp_add_const]
      exact congrArg (fun g : ℝ → ℝ => deriv g y) (funext dp)
    have evenDD (y : ℝ) : deriv (deriv (kernel fc)) (-y) = deriv (deriv (kernel fc)) y := by
      have h := deriv_comp_neg (deriv (kernel fc)) y
      rw [funext oddD] at h
      simpa using (neg_inj.mp (by simpa only [deriv.fun_neg] using h)).symm
    let U := T.erase t
    have low (s) (hs : s ∈ U) : 1.25 ≤ |x s| := by
      have h := sepX s (Finset.mem_of_mem_erase hs) t ht (Finset.ne_of_mem_erase hs)
      simpa [x,centered] using h
    have sp (i) (hi : i ∈ T) (j) (hj : j ∈ T) (hne : i ≠ j) : 1 ≤ |x i-x j| :=
      (by norm_num : (1:ℝ) ≤ 1.25).trans (sepX i hi j hj hne)
    let W (s : ℝ) := 1 / (F |x s|)^4
    have denFirst := denFirstAux x m mm65 rangeX
    have cap (s d : ℝ) (hd : 0 < d) (hu : d ≤ 4) (hx : d ≤ |x s|) : W s ≤ 1/(3.1*d)^4 := by
      have e := denFirst s d hd hu hx
      dsimp only [W]
      gcongr
    have chord (s : ℝ) (hx : 0.01 ≤ |x s|) : 2*|x s| ≤ F (abs (x s)) := by
      simpa only [F,div_mul_eq_mul_div] using
        (AetherAway.den_lower m (abs (x s)) 0.01 mm65 (by norm_num) (by norm_num) hx (rangeX s)).2
    have simple (s X L : ℝ) (hX : 0 < X) (_hx : X ≤ |x s|)
        (hL : 0 < L) (hl : L ≤ F (abs (x s))) : W s ≤ (1.009+0.01647*(4*p+4/X))/L^4 := by
      apply le_trans (show W s ≤ 1/L^4 by dsimp only [W]; gcongr)
      gcongr
      dsimp [p]
      linarith only [show 0 < 4/X by positivity]
    have us : U ⊆ T := Finset.erase_subset ..
    have budget : ∑ s ∈ U, W s ≤ 0.01105 := by
      let M (d : ℝ) := 1/(3.1*d)^4
      have h := packed T x W F sp simple chord M (fun d hd => by dsimp [M]; positivity)
        cap U us 1.25 (M 1.25) (by norm_num) (by norm_num) (by norm_num [M]) low
        (fun s hs => cap s _ (by norm_num) (by norm_num) (low s hs))
      exact h.trans (by norm_num [M])
    let term (s : ℝ) := α s * ((deriv (kernel fc) (t-s) : ℝ) : ℂ) +
      β s * ((deriv (deriv (kernel fc)) (t-s) : ℝ) : ℂ)
    have tb (s : ℝ) (hs : s ∈ U) : ‖term s‖ ≤ m*9.28*W s := by
      let y := |x s|
      let S := |Real.sin (Real.pi*y)|
      let C := |Real.cos (Real.pi*y)|
      have hs0 : 1.25 ≤ y := low s hs
      have e := denFirst s 1.25 (by norm_num) (by norm_num) hs0
      change 3.1*1.25 ≤ F y at e
      have pos : 0 < F y := by linarith only [e]
      have ab := AetherAway.envelopeAux m H mm Fder @Hprod (by norm_num : (0:ℝ)<1.25) hs0
        (rangeX s) pos le_rfl (le_refl S) (le_refl C)
      have unit : S^2+C^2=1 := by simp [S,C,sq_abs,Real.sin_sq_add_cos_sq]
      have sc : S^3*C ≤ 1/3 := by
        have fact : 0 ≤ (S^2-3/4)^2*(S^4+S^2/2+3/16) := by positivity
        have ub : (S^3*C)^2 ≤ 27/256 := by
          linarith only [fact,congrArg (fun z : ℝ => S^6*z) unit]
        by_contra! bad
        linarith only [ub,mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1/3) bad]
      have s4 : S^4 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (Real.pi*y)) 4
      have d1 : |deriv H y| ≤ 7.4 * W s := by
        apply ab.2.trans
        change _ ≤ 7.4*(1/(F y)^4)
        rw [← div_eq_mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc
          _ = 4*(22/7)*(S^3*C)+4*S^4/1.25 := by ring
          _ ≤ 4*(22/7)*(1/3)+4*1/1.25 := by gcongr
          _ ≤ _ := by norm_num
      have d2 := (AetherNearSpike.kernelJets fc m rfl mm65 y (by linarith only [hs0]) (rangeX s)
        (by change 2.83 ≤ F y; linarith only [e])).1
      change |deriv (deriv H) y| ≤ 110*W s at d2
      have a := liftAbs s _ dp (fun z => by rw [oddD,abs_neg])
      have b := liftAbs s _ pp (fun z => by rw [evenDD])
      have h1 : |deriv (kernel fc) (t-s)| = m*|deriv H y| := by
        rw [(rescale y).1,abs_mul,abs_inv,abs_of_pos mm,mul_inv_cancel_left₀ mm.ne',a]
      have h2 : |deriv (deriv (kernel fc)) (t-s)| = m^2*|deriv (deriv H) y| := by
        rw [(rescale y).2,abs_mul,abs_pow,abs_inv,abs_of_pos mm,inv_pow,mul_inv_cancel_left₀ (pow_ne_zero _ mm.ne'),b]
      have cc := weak s (us hs)
      have ca : ‖α s‖ ≤ 1.009 := by
        have h := norm_sub_norm_le (α s) (v s)
        rw [hv s (us hs)] at h
        linarith only [h,cc.1]
      apply (norm_add_le ..).trans
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,h1,h2]
      have h3 := mul_le_mul ca d1 (abs_nonneg _) (by norm_num)
      have h4 := mul_le_mul cc.2 d2 (abs_nonneg _) (by norm_num)
      change m*‖β s‖*_ ≤ _ at h4
      have wp : 0 ≤ W s := by dsimp [W]; positivity
      linarith only [mul_le_mul_of_nonneg_left h3 mm.le,mul_le_mul_of_nonneg_left h4 mm.le,
        mul_nonneg mm.le wp]
    have eq : (∑ s ∈ U, term s) + β t * ((deriv (deriv (kernel fc)) 0 : ℝ) : ℂ) = 0 := by
      have h := (hαβ t ht).2
      change (∑ s ∈ T, term s) = 0 at h
      rw [← Finset.sum_erase_add _ term ht] at h
      simpa only [term,sub_self,kd,Complex.ofReal_zero,mul_zero,zero_add,U] using h
    have eb := congrArg norm (eq_neg_of_add_eq_zero_left eq)
    rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs] at eb
    have tr := (norm_sum_le U term).trans (Finset.sum_le_sum tb)
    rw [← Finset.mul_sum,eb] at tr
    have cap' := tr.trans (mul_le_mul_of_nonneg_left budget (by positivity))
    change m*‖β t‖ ≤ 0.008
    apply le_of_mul_le_mul_left (a := 12.92*m) _ (by positivity)
    linarith only [cap',mul_le_mul_of_nonneg_left diag (norm_nonneg (β t)),mm]

  binPeel (T : Finset ℝ) (x W : ℝ → ℝ)
      (sepX : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ |x i-x j|) (U : Finset ℝ) (hU : U ⊆ T) (d K : ℝ) (hk : 0 ≤ K)
      (low : ∀ s ∈ U, d ≤ |x s|) (first : ∀ s ∈ U, |x s| < d+1 → W s ≤ K) :
      ∑ s ∈ U, W s ≤ 2*K+∑ s ∈ U.filter (fun s => ¬ |x s| < d+1), W s := by
    classical
    have shiftedRows := AetherAway.shiftedRowsAux T x sepX
    let V := U.filter fun s => |x s| < d+1
    let cap (j : ℕ) := if j=0 then K else 0
    have cN (N : ℕ) : ∑ j ∈ Finset.range N, cap j ≤ K := by
      cases N with
      | zero => simpa using hk
      | succ N => simp [cap]
    have hh := shiftedRows V ((Finset.filter_subset _ _).trans hU) d
      (fun s hs => low s (Finset.mem_filter.mp hs).1) cap (by intro j; simp [cap]; split_ifs <;> positivity) K cN
    have vv : ∑ s ∈ V, W s ≤ 2*K := by
      apply (Finset.sum_le_sum ?_).trans hh
      intro s hs
      have hh := Finset.mem_filter.mp hs
      have z : ⌊|x s|-d⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith only [hh.2])
      simpa [z,cap] using first s hh.1 hh.2
    rw [← Finset.sum_filter_add_sum_filter_not U (fun s => |x s| < d+1) W]
    exact add_le_add vv (le_refl _)
  denFirstAux (x : ℝ → ℝ) (m : ℝ) (mm65 : 65 ≤ m) (rangeX : ∀ s, |x s| ≤ m/2) (s d : ℝ) (hd : 0 < d) (hu : d ≤ 4) (hs : d ≤ |x s|) :
      let F (y : ℝ) := m*Real.sin ((Real.pi/m)*y)
      3.1*d ≤ F (abs (x s)) := by
    intro F
    have mm : 0 < m := by linarith only [mm65]
    let u := Real.pi*d/m
    have du : 0 < u := by dsimp [u]; positivity
    have um : u*m = Real.pi*d := div_mul_cancel₀ _ mm.ne'
    have ub : u ≤ 1/4 := (div_le_iff₀ mm).mpr (by
      linarith only [mul_le_mul_of_nonneg_left hu Real.pi_pos.le,Real.pi_lt_four,mm65])
    have cub := Real.sin_gt_sub_cube du
    have u3 : u^3 ≤ (1/4 : ℝ)^2*u := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ du.le ub 2) du.le
    have lc : 0.989*u ≤ Real.sin u := by linarith only [cub,u3,du]
    have xt : Real.pi*abs (x s)/m ≤ Real.pi/2 := (div_le_iff₀ mm).mpr
      (by linarith only [mul_le_mul_of_nonneg_left (rangeX s) Real.pi_pos.le])
    have mono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [du,Real.pi_pos] : -(Real.pi/2) ≤ u)
      xt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs Real.pi_pos.le) mm.le)
    dsimp [F]
    rw [div_mul_eq_mul_div]
    linarith only [mul_le_mul_of_nonneg_right (lc.trans mono) mm.le,um,
      mul_le_mul_of_nonneg_right Real.pi_gt_d4.le hd.le,hd]
  centeredSeparation (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1)
      (δ : ℝ) (hs : ENNReal.ofReal δ ≤ minSep (circlePts T))
      (t i j : ℝ) (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
      let centered (x : ℝ) := x - (round x : ℤ)
      δ ≤ |centered (i-t) - centered (j-t)| := by
    intro centered
    have ni : (i : UnitAddCircle) ≠ (j : UnitAddCircle) := by
      apply fun he => hne ?_
      apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0) _ _).mp he
      · simpa using hT i hi
      · simpa using hT j hj
    have ci : (i : UnitAddCircle) ∈ circlePts T := Finset.mem_image.mpr ⟨i,hi,rfl⟩
    have cj : (j : UnitAddCircle) ∈ circlePts T := Finset.mem_image.mpr ⟨j,hj,rfl⟩
    have e : minSep (circlePts T) ≤ ENNReal.ofReal (dist (i : UnitAddCircle) (j : UnitAddCircle)) :=
      iInf_le_of_le (i : UnitAddCircle) (iInf_le_of_le ci (iInf_le_of_le (j : UnitAddCircle)
        (iInf_le_of_le cj (iInf_le _ ni))))
    have lower := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hs.trans e)
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq] at lower
    simp only [inv_one,one_mul,mul_one] at lower
    apply lower.trans
    have h := round_le (i-j) (round (i-t)-round (j-t))
    simp only [Int.cast_sub] at h
    convert h using 1 <;> unfold centered <;> congr 1 <;> ring

  kernelForm (fc : ℕ) (m : ℝ) (hm : m = (fc:ℝ)/2+1) (mm : 0 < m) :
    let H (x : ℝ) := kernel fc (m⁻¹*x)
    let A (y : ℝ) := Real.sin (Real.pi*y)^4
    let F (y : ℝ) := m*Real.sin ((Real.pi/m)*y)
    let G (y : ℝ) := Real.pi*Real.cos ((Real.pi/m)*y)
    let B (y : ℝ) := 1/F y^4
    (∀ x : ℝ, HasDerivAt F (G x) x) ∧ (∀ {x : ℝ}, F x ≠ 0 → H =ᶠ[nhds x] A*B) := by
    intro H A F G B
    have Fder (x : ℝ) : HasDerivAt F (G x) x := by
      have line : HasDerivAt (fun y : ℝ => (Real.pi/m)*y) (Real.pi/m) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.pi/m)
      exact (show G x = m*(Real.cos (Real.pi/m*x)*(Real.pi/m)) by dsimp [G]; field_simp <;> ring) ▸ line.sin.const_mul m
    refine ⟨Fder,?_⟩
    intro x hx
    filter_upwards [(Fder x).continuousAt.eventually_ne hx] with y hy
    have ns : Real.sin (Real.pi * (m⁻¹*y)) ≠ 0 := by
      intro h
      apply hy
      simp [F, show Real.pi/m*y = Real.pi*(m⁻¹*y) by ring, h]
    simp only [H,kernel,ns,if_false,Pi.mul_apply,A,B,F]
    rw [← hm]
    change (Real.sin (m*Real.pi*(m⁻¹*y))/(m*Real.sin (Real.pi*(m⁻¹*y))))^4 = _
    rw [show m*Real.pi*(m⁻¹*y) = Real.pi*y by field_simp,
      show Real.pi*(m⁻¹*y) = Real.pi/m*y by ring, div_pow]
    ring
  kernelFacts (fc n : ℕ) (hn : fc = n+n) :
      ContDiff ℝ (3:ℕ) (kernel fc) ∧ deriv (deriv (kernel fc)) 0 =
        -(Real.pi ^ 2 / 3) * fc * (fc + 4) := by
    classical
    have halfEq : (fc : ℝ) / 2 = (n : ℝ) := by rw [hn]; push_cast; ring
    let P : Polynomial ℝ := (Polynomial.Chebyshev.U ℝ (n : ℤ) *
      Polynomial.C (((n : ℝ) + 1)⁻¹)) ^ 4
    have hm : (n : ℝ) + 1 ≠ 0 := by positivity
    have represent : kernel fc = fun t => P.eval (Real.cos (Real.pi * t)) := by
      clear * - halfEq hm
      funext t
      simp only [P, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, kernel, halfEq]
      split_ifs with hs
      · have hc := Real.sin_sq_add_cos_sq (Real.pi * t)
        rw [hs] at hc
        rcases (sq_eq_one_iff).mp (by linarith only [hc] : Real.cos (Real.pi * t) ^ 2 = 1) with e | e
        · simp [e, Polynomial.Chebyshev.U_eval_one, hm]
        · rw [e, Polynomial.Chebyshev.U_eval_neg_one]
          rcases Int.units_eq_one_or ((n : ℤ).negOnePow) with h | h <;> simp [h, hm] <;> field_simp <;> ring
      · congr 1
        have hu := Polynomial.Chebyshev.U_real_cos (Real.pi * t) (n : ℤ)
        push_cast at hu
        rw [mul_assoc, ← hu]
        field_simp
    have angle (t : ℝ) : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have slope : deriv (kernel fc) = fun t =>
        P.derivative.eval (Real.cos (Real.pi * t)) * (-Real.sin (Real.pi * t) * Real.pi) := by
      rw [represent]
      funext t
      exact ((P.hasDerivAt _).comp t ((angle t).cos)).deriv
    have curvature : deriv (deriv (kernel fc)) 0 =
        -(Real.pi ^ 2 / 3) * fc * (fc + 4) := by
      clear * - slope angle hn hm
      rw [slope]
      have hh := (((P.derivative.hasDerivAt _).comp 0 ((angle 0).cos)).mul
        (((angle 0).sin.neg).mul_const Real.pi)).deriv
      refine hh.trans ?_
      simp [Function.comp_apply, P, Polynomial.derivative_pow, Polynomial.derivative_mul,
        Polynomial.Chebyshev.derivative_U_eval_one_eq_div, Polynomial.Chebyshev.U_eval_one, hn]
      field_simp
      ring
    refine ⟨?_,curvature⟩
    rw [represent]
    have hP : ContDiff ℝ (3:ℕ) (fun x : ℝ => P.eval x) := by
      simpa only [Polynomial.aeval_def,Algebra.algebraMap_self,Polynomial.eval₂_id] using (P.contDiff_aeval (𝕜 := ℝ) (3:ℕ))
    exact hP.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  kernelSym (fc : ℕ) (hev : Even fc) :
      Function.Periodic (kernel fc) 1 ∧ Function.Periodic (deriv (kernel fc)) 1 ∧
      (∀ y : ℝ, deriv (kernel fc) (-y) = -deriv (kernel fc) y) := by
    have ke : (fun s : ℝ => kernel fc (-s)) = kernel fc := by
      funext s; simp [kernel,mul_neg,Real.sin_neg]
    have per := AetherNearSpike.periodicKernel fc hev
    have dp : Function.Periodic (deriv (kernel fc)) 1 := by
      intro y
      rw [← deriv_comp_add_const]
      exact congrArg (fun f : ℝ → ℝ => deriv f y) (funext per)
    have oddD (y : ℝ) : deriv (kernel fc) (-y) = -deriv (kernel fc) y := by
      have h := deriv_comp_neg (kernel fc) y
      rw [ke] at h
      linarith only [h]
    exact ⟨per,dp,oddD⟩
  liftCentered (m : ℝ) (mm : 0 < m) (t s : ℝ) (f : ℝ → ℝ) (period : Function.Periodic f 1)
        (sym : ∀ y, |f (-y)| = |f y|) :
        let centered (y : ℝ) := y - (round y : ℤ)
        let x := fun s : ℝ => m*centered (s-t)
        |f (t-s)| = |f (m⁻¹*abs (x s))| := by
      intro centered x
      have he : f (centered (s-t)) = f (s-t) := by
        simpa [centered] using period.sub_int_mul_eq (x := s-t) (round (s-t))
      rw [← neg_sub s t, sym, ← he]
      simp only [x, abs_mul, abs_of_pos mm, inv_mul_cancel_left₀ mm.ne']
      rcases le_total 0 (centered (s-t)) with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,sym]
  packed (T : Finset ℝ) (x W F : ℝ → ℝ)
      (sepX : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ |x i-x j|)
      (simple : ∀ (s X L : ℝ), 0 < X → X ≤ |x s| → 0 < L → L ≤ F |x s| →
        W s ≤ (1.009+0.01647*(4*(22/7)+4/X))/L^4)
      (chord : ∀ s, 0.01 ≤ |x s| → 2*|x s| ≤ F |x s|)
      (major : ℝ → ℝ) (majorPos : ∀ d, 0 < d → 0 ≤ major d)
      (broad : ∀ s d, 0 < d → d ≤ 4 → d ≤ |x s| → W s ≤ major d)
      (U : Finset ℝ) (hU : U ⊆ T) (d K : ℝ) (hd : 0.5 ≤ d) (hu : d ≤ 2)
      (hk : 0 ≤ K) (low : ∀ s ∈ U, d ≤ |x s|) (first : ∀ s ∈ U, W s ≤ K) :
      let tailSum (d : ℝ) := (1.009+0.01647*(4*(22/7)+4/(d+3)))/16*
        (1/(d+3)^4+1/(3*(d+3)^3))
      ∑ s ∈ U, W s ≤ 2*(K+major (d+1)+major (d+2)+tailSum d) := by
    classical
    intro tailSum
    have rowBudget := AetherAway.rowBudgetAux T x W F sepX simple chord
    have peel := binPeel T x W sepX
    let V := U.filter fun s => ¬ |x s| < d+1
    let Z := V.filter fun s => ¬ |x s| < (d+1)+1
    have vsub : V ⊆ T := (Finset.filter_subset _ _).trans hU
    have zsub : Z ⊆ T := (Finset.filter_subset _ _).trans vsub
    have vl (s : ℝ) (hs : s ∈ V) : d+1 ≤ |x s| := by linarith only [le_of_not_gt (Finset.mem_filter.mp hs).2]
    have zl (s : ℝ) (hs : s ∈ Z) : d+2 ≤ |x s| := by
      linarith only [le_of_not_gt (Finset.mem_filter.mp hs).2]
    have dp : 0 < d := by linarith only [hd]
    have v := peel U hU d K hk low (fun s hs _ => first s hs)
    have z := peel V vsub (d+1) (major (d+1)) (majorPos _ (by positivity)) vl
      (fun s hs _ => broad s _ (by positivity) (by linarith only [hu]) (vl s hs))
    have w := rowBudget Z zsub (d+2) (major (d+2)) (by linarith only [hd])
      (majorPos _ (by positivity)) zl
      (fun s hs => broad s _ (by positivity) (by linarith only [hu]) (zl s hs))
    change _ ≤ 2*K+∑ s ∈ V, W s at v
    change _ ≤ 2*major (d+1)+∑ s ∈ Z, W s at z
    rw [show d+2+1 = d+3 by ring] at w
    dsimp only [tailSum]
    linarith only [v,z,w]

end SuperResolution
