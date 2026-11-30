-- Prove2me | solution 1 for SuperResolution.interpolation_coefficient_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T00:34:02.506702+00:00
-- url     : https://prove2.me/submissions/3ad3dd05-b6fd-47bf-8a48-60e98dcefed6

import Mathlib
import Definitions.hex_18.hex_69.Def_SuperResolution_Basic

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
end

open MeasureTheory

namespace SuperResolution

theorem _root_.solution (fc : ℕ) (hfc : 128 ≤ fc) (hev : Even fc)
    (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 1)
    (hsep : ENNReal.ofReal (2 / fc) ≤ minSep (circlePts T))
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
        2/(fc : ℝ) ≤ dist (s : UnitAddCircle) (t : UnitAddCircle) := by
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
      have db : 2/(fc : ℝ) ≤ |a-b| := sep.trans QuotientAddGroup.norm_mk_le_norm
      have pos : 0 < (fc : ℝ) := by exact_mod_cast (show 0 < fc by omega)
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (fc : ℝ)/2+1)]
      linarith only [(div_le_iff₀ pos).mp db, abs_nonneg (a-b)]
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
