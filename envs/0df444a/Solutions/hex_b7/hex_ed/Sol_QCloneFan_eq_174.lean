-- Prove2me | solution 1 for QCloneFan.eq_174
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:15:59.42647+00:00
-- url     : https://prove2.me/submissions/a3c65d65-d94a-4436-bb38-1176e6ca5d3a

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

open Matrix QCloneFan
open scoped ComplexConjugate

theorem solution (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ Real.pi / 2) (φ : ℝ) :
    let img : Fin 2 → Fin 2 × Fin 2 → ℂ := fun j p =>
      if j = 0 then (if p = (0, 0) then 1 else 0)
      else (if p = (1, 0) then (Real.cos η : ℂ) else 0) + (if p = (0, 1) then (Real.sin η : ℂ) else 0)
    let v : Fin 2 × Fin 2 → ℂ := fun p => ∑ j, equator φ j * img j p
    v = (fun p => (1 / Real.sqrt 2 : ℂ) * ((if p = (0, 0) then 1 else 0) +
        (Real.cos η : ℂ) * Complex.exp (φ * Complex.I) * (if p = (1, 0) then 1 else 0) +
        (Real.sin η : ℂ) * Complex.exp (φ * Complex.I) * (if p = (0, 1) then 1 else 0))) ∧
    expect (QAlgorithms.traceRight (ketbra v v)) (equator φ) = (((1 + Real.cos η) / 2 : ℝ) : ℂ) ∧
    expect (QAlgorithms.traceLeft (ketbra v v)) (equator φ) = (((1 + Real.sin η) / 2 : ℝ) : ℂ) ∧
    (η = Real.pi / 4 → (1 + Real.cos η) / 2 = 1 / 2 + 1 / Real.sqrt 8) ∧
    1 / 2 + 1 / Real.sqrt 8 > 5 / 6 := by
  intro img v
  set E := Complex.exp (φ * Complex.I) with hEdef
  have hE : conj E * E = 1 := by
    rw [hEdef, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    simp
  have hcs : ((Real.cos η : ℝ) : ℂ) ^ 2 + ((Real.sin η : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq]
    simp
  have hv00 : v (0, 0) = 1 / Real.sqrt 2 := by
    simp [v, img, equator, Fin.sum_univ_two]
  have hv10 : v (1, 0) = Real.cos η * E / Real.sqrt 2 := by
    simp [v, img, equator, Fin.sum_univ_two, hEdef]; ring
  have hv01 : v (0, 1) = Real.sin η * E / Real.sqrt 2 := by
    simp [v, img, equator, Fin.sum_univ_two, hEdef]; ring
  have hv11 : v (1, 1) = 0 := by
    simp [v, img, equator, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;> simp [hv00, hv10, hv01, hv11] <;> ring
  · simp only [expect, braket, QAlgorithms.traceRight, ketbra, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fin.sum_univ_two, hv00, hv10, hv01, hv11]
    generalize Real.cos η = c at hcs ⊢
    generalize Real.sin η = s at hcs ⊢
    simp [equator, ← hEdef, Complex.conj_ofReal, map_div₀]
    field_simp
    linear_combination (2 * (s:ℂ)^2 + 4 * (c:ℂ) + 2 * (c:ℂ)^2 * (E * conj E + 1)) * hE
      - ((c:ℂ) + 1) * (((Real.sqrt 2 : ℝ) : ℂ)^2 + 2) * h2 + 2 * hcs
  · simp only [expect, braket, QAlgorithms.traceLeft, ketbra, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fin.sum_univ_two, hv00, hv10, hv01, hv11]
    generalize Real.cos η = c at hcs ⊢
    generalize Real.sin η = s at hcs ⊢
    simp [equator, ← hEdef, Complex.conj_ofReal, map_div₀]
    field_simp
    linear_combination (2 * (c:ℂ)^2 + 4 * (s:ℂ) + 2 * (s:ℂ)^2 * (E * conj E + 1)) * hE
      - ((s:ℂ) + 1) * (((Real.sqrt 2 : ℝ) : ℂ)^2 + 2) * h2 + 2 * hcs
  · intro h
    rw [h, Real.cos_pi_div_four]
    have : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8:ℝ) = 2^2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [this]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hp : 0 < Real.sqrt 2 := by positivity
    field_simp
    nlinarith
  · have h8 : Real.sqrt 8 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h8p : 0 < Real.sqrt 8 := by positivity
    rw [gt_iff_lt, ← sub_pos]
    have : 1 / 2 + 1 / Real.sqrt 8 - 5 / 6 = (3 - Real.sqrt 8) / (3 * Real.sqrt 8) := by
      field_simp; ring
    rw [this]; positivity
