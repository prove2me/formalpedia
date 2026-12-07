-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P47.hardy_success_probability
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:19:01.024051+00:00
-- url     : https://prove2.me/submissions/0ed1d950-d8f1-41a4-9663-afd0fbb5d0d0

import Mathlib
import Definitions.hex_01.hex_d8.Def_QAlgorithms_Papers_Independent_Intakethird100_P47

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P47
open scoped ComplexConjugate BigOperators

namespace HardySuccessAux

theorem inner_eq_sum (u v : EuclideanSpace ℂ (Bool × Bool)) :
    inner ℂ u v = ∑ i, conj (u i) * v i := by
  simp [PiLp.inner_apply, mul_comm]

theorem inner_phi3 (d : HardyParameters) (v : EuclideanSpace ℂ (Bool × Bool)) :
    inner ℂ v (hardyPhi d 3) = conj (v (false, false)) := by
  rw [inner_eq_sum]
  simp [hardyPhi, tensorVec, ket, Fintype.sum_prod_type]

theorem phi0_apply (d : HardyParameters) (i j : Bool) :
    hardyPhi d 0 (i, j) =
      (if i then -conj (d.alpha false) else conj (d.beta false)) *
      (if j then -conj (d.alpha true) else conj (d.beta true)) := by
  cases i <;> cases j <;> simp [hardyPhi, tensorVec, localKet, ket]

theorem phi1_apply (d : HardyParameters) (i j : Bool) :
    hardyPhi d 1 (i, j) = (if i then 0 else 1) * (if j then d.beta true else d.alpha true) := by
  cases i <;> cases j <;> simp [hardyPhi, tensorVec, localKet, ket]

theorem phi2_apply (d : HardyParameters) (i j : Bool) :
    hardyPhi d 2 (i, j) = (if i then d.beta false else d.alpha false) * (if j then 0 else 1) := by
  cases i <;> cases j <;> simp [hardyPhi, tensorVec, localKet, ket]

theorem inner_phi01 (d : HardyParameters) : inner ℂ (hardyPhi d 0) (hardyPhi d 1) = 0 := by
  rw [inner_eq_sum]
  simp [Fintype.sum_prod_type, phi0_apply, phi1_apply]
  ring

theorem inner_phi02 (d : HardyParameters) : inner ℂ (hardyPhi d 0) (hardyPhi d 2) = 0 := by
  rw [inner_eq_sum]
  simp [Fintype.sum_prod_type, phi0_apply, phi2_apply]
  ring

theorem inner_phi12 (d : HardyParameters) :
    inner ℂ (hardyPhi d 1) (hardyPhi d 2) = conj (d.alpha true) * d.alpha false := by
  rw [inner_eq_sum]
  simp [Fintype.sum_prod_type, phi1_apply, phi2_apply]

theorem v1_eq (d : HardyParameters) : gsStep [hardyPhi d 0] (hardyPhi d 1) = hardyPhi d 1 := by
  simp [gsStep, gsDenominatorSq, gsResidual, inner_phi01]

theorem den2_eq (d : HardyParameters) :
    gsDenominatorSq [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2) =
      1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 := by
  simp [gsDenominatorSq, inner_phi02, inner_phi12, mul_pow]
  ring

theorem v2_ff (d : HardyParameters) :
    gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2) (false, false) =
      ((Real.sqrt (1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2) : ℂ))⁻¹ *
        (d.alpha false * (1 - ((‖d.alpha true‖ ^ 2 : ℝ) : ℂ))) := by
  rw [gsStep, den2_eq]
  simp [gsResidual, inner_phi02, inner_phi12, phi1_apply, phi2_apply]
  left
  rw [← Complex.mul_conj', mul_comm (d.alpha true)]
  ring

theorem step3_ff (d : HardyParameters) (v2 : EuclideanSpace ℂ (Bool × Bool))
    (h : 0 < gsDenominatorSq [hardyPhi d 0, hardyPhi d 1, v2] (hardyPhi d 3)) :
    ‖gsStep [hardyPhi d 0, hardyPhi d 1, v2] (hardyPhi d 3) (false, false)‖ ^ 2 =
      gsDenominatorSq [hardyPhi d 0, hardyPhi d 1, v2] (hardyPhi d 3) := by
  set D := gsDenominatorSq [hardyPhi d 0, hardyPhi d 1, v2] (hardyPhi d 3) with hD
  have hres : gsResidual [hardyPhi d 0, hardyPhi d 1, v2] (hardyPhi d 3) (false, false) =
      (D : ℂ) := by
    rw [hD]
    have h3 : hardyPhi d 3 (false, false) = 1 := by simp [hardyPhi, tensorVec, ket]
    simp only [gsResidual, gsDenominatorSq, inner_phi3, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, h3, add_zero, Complex.conj_mul', Complex.norm_conj]
    push_cast
    ring
  rw [gsStep, ← hD]
  simp only [PiLp.smul_apply, smul_eq_mul, hres, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h, abs_of_pos (Real.sqrt_pos.2 h)]
  rw [mul_pow, inv_pow, Real.sq_sqrt h.le]
  field_simp

theorem psiH_eq (d : HardyParameters) :
    psiH d = gsStep [hardyPhi d 0, hardyPhi d 1,
      gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)] (hardyPhi d 3) := by
  simp [psiH, hardyGS, v1_eq]

theorem behavior_ff (d : HardyParameters) (psi : EuclideanSpace ℂ (Bool × Bool)) :
    hardyBehavior d (pureDensity psi) false false false false = ‖psi (false, false)‖ ^ 2 := by
  simp [hardyBehavior, effectProb, pureDensity, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, tensorVec, localKet, ket]
  rw [Complex.sq_norm, Complex.normSq_apply]

theorem den3_eq (d : HardyParameters) :
    gsDenominatorSq [hardyPhi d 0, hardyPhi d 1,
      gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)] (hardyPhi d 3) =
      (‖d.alpha false * d.alpha true‖ ^ 2 * ‖d.beta false * d.beta true‖ ^ 2) /
        (1 - ‖d.alpha false * d.alpha true‖ ^ 2) := by
  have hx := d.normalized false
  have hy := d.normalized true
  have h0 := d.alpha_pos false
  have h1 := d.alpha_pos true
  have h0' := d.alpha_lt_one false
  have h1' := d.alpha_lt_one true
  have hxy : 0 < 1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 := by nlinarith
  simp only [gsDenominatorSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    inner_phi3, Complex.norm_conj, v2_ff, phi0_apply, phi1_apply]
  have e1 : (1 : ℂ) - ((‖d.alpha true‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖d.alpha true‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  simp only [Bool.false_eq_true, if_false, one_mul, norm_mul, Complex.norm_conj, norm_inv, e1,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hxy), add_zero]
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hxy.le, mul_pow, sq_abs]
  have hb : ‖d.beta false‖ ^ 2 = 1 - ‖d.alpha false‖ ^ 2 := by linarith
  have he : ‖d.beta true‖ ^ 2 = 1 - ‖d.alpha true‖ ^ 2 := by linarith
  simp only [mul_pow, hb, he]
  field_simp
  ring

end HardySuccessAux

open HardySuccessAux in
theorem solution (d : HardyParameters) :
    let q := hardyBehavior d (pureDensity (psiH d)) false false false false
    q = ‖inner ℂ (psiH d) (hardyPhi d 3)‖ ^ 2 ∧
    q = 1 - ∑ i : Fin 3, ‖inner ℂ (hardyGS d (Fin.castSucc i)) (hardyPhi d 3)‖ ^ 2 ∧
    q = (‖d.alpha false * d.alpha true‖ ^ 2 * ‖d.beta false * d.beta true‖ ^ 2) /
      (1 - ‖d.alpha false * d.alpha true‖ ^ 2) ∧
    0 < 1 - ‖d.alpha false * d.alpha true‖ ^ 2 := by
  intro q
  have hq : q = ‖psiH d (false, false)‖ ^ 2 := behavior_ff d _
  have h0 := d.alpha_pos false
  have h1 := d.alpha_pos true
  have h0' := d.alpha_lt_one false
  have h1' := d.alpha_lt_one true
  have hx := d.normalized false
  have hy := d.normalized true
  have hpos : 0 < 1 - ‖d.alpha false * d.alpha true‖ ^ 2 := by
    rw [norm_mul, mul_pow]; nlinarith
  have hbe : 0 < ‖d.beta false * d.beta true‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    apply mul_pos <;> nlinarith
  have hac : 0 < ‖d.alpha false * d.alpha true‖ ^ 2 := by
    rw [norm_mul, mul_pow]; positivity
  have hD := den3_eq d
  have hDpos : 0 < gsDenominatorSq [hardyPhi d 0, hardyPhi d 1,
      gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)] (hardyPhi d 3) := by
    rw [hD]; positivity
  have hpsi : ‖psiH d (false, false)‖ ^ 2 = gsDenominatorSq [hardyPhi d 0, hardyPhi d 1,
      gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)] (hardyPhi d 3) := by
    rw [psiH_eq]; exact step3_ff d _ hDpos
  refine ⟨?_, ?_, ?_, hpos⟩
  · rw [hq, inner_phi3, Complex.norm_conj]
  · rw [hq, hpsi]
    simp [Fin.sum_univ_three, hardyGS, v1_eq, gsDenominatorSq, add_assoc]
  · rw [hq, hpsi, hD]
