-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P47.hardy_selected_ideal_probabilities
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:53:40.546628+00:00
-- url     : https://prove2.me/submissions/2931a461-d84d-4a81-8c7f-48266a711f3d

import Mathlib
import Definitions.hex_01.hex_d8.Def_QAlgorithms_Papers_Independent_Intakethird100_P47

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P47
open scoped ComplexConjugate BigOperators

namespace HardySelAux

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

theorem effect_pure (u v : EuclideanSpace ℂ (Bool × Bool)) :
    effectProb (pureDensity u) (pureDensity v) = ‖inner ℂ u v‖ ^ 2 := by
  rw [inner_eq_sum, ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
    ← Complex.mul_conj]
  simp only [effectProb, Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity,
    Matrix.of_apply]
  rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp
  ring

theorem v2_apply (d : HardyParameters) (k : Bool × Bool) :
    gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2) k =
      ((Real.sqrt (1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2) : ℂ))⁻¹ *
        (hardyPhi d 2 k - conj (d.alpha true) * d.alpha false * hardyPhi d 1 k) := by
  rw [gsStep, den2_eq]
  simp [gsResidual, inner_phi02, inner_phi12]

theorem psi_apply (d : HardyParameters) (k : Bool × Bool) :
    psiH d k = ((Real.sqrt (gsDenominatorSq [hardyPhi d 0, hardyPhi d 1,
      gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)] (hardyPhi d 3)) : ℂ))⁻¹ *
      (hardyPhi d 3 k - conj (hardyPhi d 0 (false, false)) * hardyPhi d 0 k
        - conj (hardyPhi d 1 (false, false)) * hardyPhi d 1 k
        - conj (gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2) (false, false)) *
          gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2) k) := by
  rw [psiH_eq, gsStep]
  simp [gsResidual, inner_phi3]
  ring_nf
  simp

theorem phi3_apply (d : HardyParameters) (i j : Bool) :
    hardyPhi d 3 (i, j) = (if i then 0 else 1) * (if j then 0 else 1) := by
  cases i <;> cases j <;> simp [hardyPhi, tensorVec, ket]

theorem hK (d : HardyParameters) :
    ((Real.sqrt (1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2) : ℂ))⁻¹ *
      ((Real.sqrt (1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2) : ℂ))⁻¹ *
      (1 - d.alpha false * conj (d.alpha false) * (d.alpha true * conj (d.alpha true))) = 1 := by
  have h0 := d.alpha_pos false
  have h1 := d.alpha_pos true
  have h0' := d.alpha_lt_one false
  have h1' := d.alpha_lt_one true
  have hx := d.normalized false
  have hy := d.normalized true
  have hN : 0 < 1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 := by nlinarith
  simp only [Complex.mul_conj']
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt hN.le]
  push_cast
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.ofReal_one]
  exact inv_mul_cancel₀ (by exact_mod_cast hN.ne')

theorem hn (d : HardyParameters) (P : Bool) :
    d.alpha P * conj (d.alpha P) + d.beta P * conj (d.beta P) = 1 := by
  simp only [Complex.mul_conj']; exact_mod_cast d.normalized P

theorem inner_phi0_psi (d : HardyParameters) : inner ℂ (hardyPhi d 0) (psiH d) = 0 := by
  rw [inner_eq_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, psi_apply, v2_apply, phi0_apply,
    phi1_apply, phi2_apply, phi3_apply]
  simp
  have hn0 := hn d false
  have hn1 := hn d true
  have hk := hK d
  generalize ((Real.sqrt (gsDenominatorSq [hardyPhi d 0, hardyPhi d 1,
    gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)] (hardyPhi d 3)) : ℂ))⁻¹ = s
  generalize ((Real.sqrt (1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2) : ℂ))⁻¹ = c at *
  grind

theorem inner_phi1_psi (d : HardyParameters) : inner ℂ (hardyPhi d 1) (psiH d) = 0 := by
  rw [inner_eq_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, psi_apply, v2_apply, phi0_apply,
    phi1_apply, phi2_apply, phi3_apply]
  simp
  have hn0 := hn d false
  have hn1 := hn d true
  have hk := hK d
  generalize ((Real.sqrt (gsDenominatorSq [hardyPhi d 0, hardyPhi d 1,
    gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)] (hardyPhi d 3)) : ℂ))⁻¹ = s
  generalize ((Real.sqrt (1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2) : ℂ))⁻¹ = c at *
  grind

theorem inner_phi2_psi (d : HardyParameters) : inner ℂ (hardyPhi d 2) (psiH d) = 0 := by
  rw [inner_eq_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, psi_apply, v2_apply, phi0_apply,
    phi1_apply, phi2_apply, phi3_apply]
  simp
  have hn0 := hn d false
  have hn1 := hn d true
  have hk := hK d
  generalize ((Real.sqrt (gsDenominatorSq [hardyPhi d 0, hardyPhi d 1,
    gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)] (hardyPhi d 3)) : ℂ))⁻¹ = s
  generalize ((Real.sqrt (1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2) : ℂ))⁻¹ = c at *
  grind

theorem inner_tt_psi (d : HardyParameters) :
    inner ℂ (tensorVec (localKet d false true false) (localKet d true true false)) (psiH d) =
      ((Real.sqrt (gsDenominatorSq [hardyPhi d 0, hardyPhi d 1,
        gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)] (hardyPhi d 3)) : ℂ))⁻¹ *
      (-(conj (d.alpha false) * conj (d.alpha true)) * (d.beta false * conj (d.beta false)) *
        (d.beta true * conj (d.beta true)) *
        (((Real.sqrt (1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2) : ℂ))⁻¹ *
          ((Real.sqrt (1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2) : ℂ))⁻¹)) := by
  rw [inner_eq_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, psi_apply, v2_apply, phi0_apply,
    phi1_apply, phi2_apply, phi3_apply, localKet, tensorVec, ket]
  simp
  have hn0 := hn d false
  have hn1 := hn d true
  have hk := hK d
  generalize ((Real.sqrt (gsDenominatorSq [hardyPhi d 0, hardyPhi d 1,
    gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)] (hardyPhi d 3)) : ℂ))⁻¹ = s
  generalize ((Real.sqrt (1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2) : ℂ))⁻¹ = c at *
  grind

end HardySelAux

open HardySelAux in
theorem solution (d : HardyParameters)
    (halpha : ∀ P, ‖d.alpha P‖ = Real.sqrt ((Real.sqrt 5 - 1) / 2)) :
    let p := hardyBehavior d (pureDensity (psiH d))
    HardyConditions p ∧
    p false false false false = (5 * Real.sqrt 5 - 11) / 2 ∧
    p true true false false = Real.sqrt 5 - 2 ∧
    0 < p false false false false ∧
    p false false false false < p true true false false := by
  intro p
  set x := (Real.sqrt 5 - 1) / 2 with hxdef
  have ht := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have ht2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have ht3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have hx0 : 0 < x := by rw [hxdef]; linarith
  have hx1 : x < 1 := by rw [hxdef]; linarith
  have hxx : x ^ 2 = 1 - x := by rw [hxdef]; nlinarith
  have ha : ∀ P, ‖d.alpha P‖ ^ 2 = x := fun P => by rw [halpha, Real.sq_sqrt hx0.le]
  have hb : ∀ P, ‖d.beta P‖ ^ 2 = 1 - x := fun P => by linarith [d.normalized P, ha P]
  set D := gsDenominatorSq [hardyPhi d 0, hardyPhi d 1,
      gsStep [hardyPhi d 0, hardyPhi d 1] (hardyPhi d 2)] (hardyPhi d 3) with hDdef
  have hDval : D = x ^ 2 * (1 - x) ^ 2 / (1 - x ^ 2) := by
    rw [hDdef, den3_eq]
    simp only [norm_mul, mul_pow, ha, hb]
    ring
  have hN : 0 < 1 - x ^ 2 := by nlinarith
  have hDpos : 0 < D := by rw [hDval]; apply div_pos <;> nlinarith
  have hbeh : ∀ A B a b, p A B a b =
      ‖inner ℂ (tensorVec (localKet d false A a) (localKet d true B b)) (psiH d)‖ ^ 2 :=
    fun A B a b => effect_pure _ _
  have hq : p false false false false = D := by
    rw [hbeh, show tensorVec (localKet d false false false) (localKet d true false false)
      = hardyPhi d 3 from rfl, ← inner_conj_symm, Complex.norm_conj, inner_phi3,
      Complex.norm_conj, psiH_eq]
    exact step3_ff d _ hDpos
  have hNa : 1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 = 1 - x ^ 2 := by
    rw [ha, ha]; ring
  have hTT : p true true false false = (1 - x) ^ 2 / (1 - x ^ 2) := by
    rw [hbeh, inner_tt_psi, hNa, ← hDdef]
    simp only [norm_mul, norm_neg, norm_inv, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hDpos), abs_of_pos (Real.sqrt_pos.2 hN)]
    simp only [mul_pow, inv_pow, Real.sq_sqrt hN.le, ha, hb]
    rw [Real.sq_sqrt hDpos.le, hDval]
    field_simp
  have hq' : D = (5 * Real.sqrt 5 - 11) / 2 := by
    rw [hDval, div_eq_iff hN.ne']
    rw [hxdef]; ring_nf; nlinarith
  have hTT' : (1 - x) ^ 2 / (1 - x ^ 2) = Real.sqrt 5 - 2 := by
    rw [div_eq_iff hN.ne', hxdef]; ring_nf; nlinarith
  refine ⟨⟨by rw [hq]; exact hDpos, ?_, ?_, ?_⟩, by rw [hq, hq'], by rw [hTT, hTT'],
    by rw [hq]; exact hDpos, ?_⟩
  · rw [hbeh]; simp [show tensorVec (localKet d false true false) (localKet d true false false)
      = hardyPhi d 2 from rfl, inner_phi2_psi]
  · rw [hbeh]; simp [show tensorVec (localKet d false false false) (localKet d true true false)
      = hardyPhi d 1 from rfl, inner_phi1_psi]
  · rw [hbeh]; simp [show tensorVec (localKet d false true true) (localKet d true true true)
      = hardyPhi d 0 from rfl, inner_phi0_psi]
  · rw [hq, hq', hTT, hTT']; nlinarith
