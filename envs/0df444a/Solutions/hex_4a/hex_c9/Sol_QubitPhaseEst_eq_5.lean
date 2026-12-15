-- Prove2me | solution 1 for QubitPhaseEst.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:17:20.499958+00:00
-- url     : https://prove2.me/submissions/ad6bd644-2d9e-40aa-9d07-e59683288ac5

import Mathlib
import Definitions.hex_e2.hex_59.Def_QubitPhaseEst_avgCost

open scoped Matrix ComplexOrder

namespace QubitPhaseEst

lemma mz_eq {N : ℕ} (x : Qb N) :
    mz x = (N : ℝ) / 2 - ((Finset.univ.filter (fun k => x k ≠ 0)).card : ℝ) := by
  unfold mz
  have : ∀ k, (if x k = 0 then (1 / 2 : ℝ) else -1 / 2) = 1 / 2 - (if x k ≠ 0 then 1 else 0) := by
    intro k; by_cases h : x k = 0 <;> simp [h] <;> norm_num
  simp_rw [this]
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_boole]
  simp [div_eq_mul_inv]

lemma mz_sub_int {N : ℕ} (x y : Qb N) : ∃ n : ℤ, mz x - mz y = n := by
  refine ⟨((Finset.univ.filter (fun k => y k ≠ 0)).card : ℤ) - ((Finset.univ.filter (fun k => x k ≠ 0)).card : ℤ), ?_⟩
  rw [mz_eq x, mz_eq y]; push_cast; ring

/-- G -/
noncomputable def G {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (s : ℝ) : ℂ :=
  ∑ x, ∑ y, R x y * ξ y x * Complex.exp (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I)

lemma phase_conj_entry {N : ℕ} (φ : ℝ) (M : Matrix (Qb N) (Qb N) ℂ) (x y : Qb N) :
    (phaseShift N φ * M * (phaseShift N φ)ᴴ) x y =
      Complex.exp (-((φ : ℂ) * (mz x : ℂ)) * Complex.I) * M x y *
        Complex.exp ((φ : ℂ) * (mz y : ℂ) * Complex.I) := by
  have h : phaseShift N φ = Matrix.diagonal fun x => Complex.exp (-((φ : ℂ) * (mz x : ℂ)) * Complex.I) := rfl
  rw [h, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Pi.star_apply]
  congr 1
  show (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

lemma trace_phase {N : ℕ} (a b : ℝ) (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    Matrix.trace (phaseShift N a * R * (phaseShift N a)ᴴ * (phaseShift N b * ξ * (phaseShift N b)ᴴ))
      = G R ξ (b - a) := by
  unfold G
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [phase_conj_entry, phase_conj_entry]
  have : Complex.exp (((((b - a) * (mz x - mz y) : ℝ)) : ℂ) * Complex.I) =
    Complex.exp (-((a : ℂ) * (mz x : ℂ)) * Complex.I) * Complex.exp ((a : ℂ) * (mz y : ℂ) * Complex.I) *
      Complex.exp (-((b : ℂ) * (mz y : ℂ)) * Complex.I) * Complex.exp ((b : ℂ) * (mz x : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [this]; ring


lemma phaseShift_zero (N : ℕ) : phaseShift N 0 = 1 := by
  unfold phaseShift; simp [Matrix.diagonal_one]

lemma trace_RUξU {N : ℕ} (s : ℝ) (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    Matrix.trace (R * phaseShift N s * ξ * (phaseShift N s)ᴴ) = G R ξ s := by
  have := trace_phase 0 s R ξ
  rw [phaseShift_zero] at this
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, sub_zero] at this
  rw [← this]; simp only [Matrix.mul_assoc, Matrix.one_mul]

lemma G_periodic {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) : Function.Periodic (G R ξ) (2 * Real.pi) := by
  intro s
  unfold G
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨n, hn⟩ := mz_sub_int x y
  congr 1
  have : (((s + 2 * Real.pi) * (mz x - mz y) : ℝ) : ℂ) * Complex.I =
      (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I) + (n * (2 * Real.pi * Complex.I)) := by
    have hnC : (mz x : ℂ) - (mz y : ℂ) = n := by exact_mod_cast hn
    push_cast
    linear_combination (2 * (Real.pi:ℂ) * Complex.I) * hnC
  rw [this, Complex.exp_add]
  have h2 : Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    have := Complex.exp_int_mul_two_pi_mul_I n
    rw [← this]
  rw [h2, mul_one]

theorem eq_5 {N : ℕ} (C : ℝ → ℝ) (hC : Continuous C) (hper : ∀ φ, C (φ + 2 * Real.pi) = C φ)
    (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    avgCost C R ξ =
      (1 / (2 * Real.pi)) * ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        C (-φ') * (Matrix.trace (R * phaseShift N φ' * ξ * (phaseShift N φ')ᴴ)).re := by
  set F : ℝ → ℝ := fun s => C (-s) * (G R ξ s).re with hF
  have hFper : Function.Periodic F (2 * Real.pi) := by
    intro s
    simp only [hF]
    rw [G_periodic R ξ s]
    congr 1
    have := hper (-(s + 2 * Real.pi))
    rw [← this]; congr 1; ring
  have h1 : ∀ φ : ℝ, (∫ φ' in (0 : ℝ)..(2 * Real.pi),
      C (φ - φ') * (Matrix.trace (phaseShift N φ * R * (phaseShift N φ)ᴴ *
      (phaseShift N φ' * ξ * (phaseShift N φ')ᴴ))).re) = ∫ s in (0 : ℝ)..(2 * Real.pi), F s := by
    intro φ
    have : ∀ φ' : ℝ, C (φ - φ') * (Matrix.trace (phaseShift N φ * R * (phaseShift N φ)ᴴ *
      (phaseShift N φ' * ξ * (phaseShift N φ')ᴴ))).re = F (φ' - φ) := by
      intro φ'
      rw [trace_phase]; simp only [hF]; congr 2; ring
    simp_rw [this]
    rw [intervalIntegral.integral_comp_sub_right F φ]
    have := hFper.intervalIntegral_add_eq (-φ) 0
    simp only [zero_add] at this
    rw [show 2 * Real.pi - φ = -φ + 2 * Real.pi by ring, zero_sub, this]
  unfold avgCost
  simp_rw [h1]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have : ∀ s, C (-s) * (Matrix.trace (R * phaseShift N s * ξ * (phaseShift N s)ᴴ)).re = F s := by
    intro s; rw [trace_RUξU]
  simp_rw [this]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end QubitPhaseEst

open QubitPhaseEst

theorem solution {N : ℕ} (C : ℝ → ℝ) (hC : Continuous C) (hper : ∀ φ, C (φ + 2 * Real.pi) = C φ)
    (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    avgCost C R ξ =
      (1 / (2 * Real.pi)) * ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        C (-φ') * (Matrix.trace (R * phaseShift N φ' * ξ * (phaseShift N φ')ᴴ)).re :=
  QubitPhaseEst.eq_5 C hC hper R ξ
