-- Prove2me | solution 1 for Golovanov2026ParallelSum.realization_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T06:15:43.808853+00:00
-- url     : https://prove2.me/submissions/5e1d761e-3722-4adf-9725-2aa2c6453713

import Mathlib

open Matrix
open scoped Pointwise

private theorem triUnit {K : Type*} [Ring K] (a b c : K) (ha : IsUnit a) :
    IsUnit (!![a, b, 0; 0, c, 0; 0, 0, a] : Matrix (Fin 3) (Fin 3) K) ↔ IsUnit c := by
  obtain ⟨x, hax, hxa⟩ := isUnit_iff_exists.mp ha
  constructor
  · intro h
    obtain ⟨B, hr, hl⟩ := isUnit_iff_exists.mp h
    have h10 : B 1 0 * a = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hl 1) 0
    have z10 : B 1 0 = 0 := calc
      _ = (B 1 0 * a) * x := by rw [mul_assoc, hax, mul_one]
      _ = _ := by rw [h10, zero_mul]
    have hcr : c * B 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hr 1) 1
    have hcl : B 1 1 * c = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, z10] using congrFun (congrFun hl 1) 1
    exact isUnit_iff_exists.mpr ⟨B 1 1, hcr, hcl⟩
  · intro h
    obtain ⟨y, hcy, hyc⟩ := isUnit_iff_exists.mp h
    refine isUnit_iff_exists.mpr ⟨!![x, -(x * b * y), 0; 0, y, 0; 0, 0, x], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, hax, hcy]
      rw [mul_assoc x b y, ← mul_assoc a x (b * y), hax, one_mul, neg_add_cancel]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, hxa, hyc]
      rw [mul_assoc (x * b) y c, hyc, mul_one, add_neg_cancel]

theorem solution {K : Type*} [NormedRing K] [NormedAlgebra ℂ K] [CompleteSpace K]
    [Nontrivial K] (Q : K) :
    spectrum ℂ (!![0, (2 : ℂ)⁻¹ • 1, 0; 0, (2 : ℂ)⁻¹ • Q, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) K) =
      {0} ∪ {z : ℂ | ∃ w ∈ spectrum ℂ Q, z = w / 2} := by
  let A : Matrix (Fin 3) (Fin 3) K := !![0, (2 : ℂ)⁻¹ • 1, 0; 0, (2 : ℂ)⁻¹ • Q, 0; 0, 0, 0]
  change spectrum ℂ A = _
  ext z
  have eqmat : algebraMap ℂ (Matrix (Fin 3) (Fin 3) K) z - A =
      !![algebraMap ℂ K z, -((2 : ℂ)⁻¹ • (1 : K)), 0;
          0, algebraMap ℂ K z - (2 : ℂ)⁻¹ • Q, 0; 0, 0, algebraMap ℂ K z] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.algebraMap_matrix_apply]
  by_cases hz : z = 0
  · subst z
    simp only [Set.mem_union, Set.mem_singleton_iff, true_or, iff_true, spectrum.mem_iff, eqmat]
    intro h
    obtain ⟨B, hr, _⟩ := isUnit_iff_exists.mp h
    have h01 : (0 : K) = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hr 2) 2
    exact zero_ne_one h01
  · have hscalar : IsUnit (algebraMap ℂ K z) := (isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ K)
    rw [spectrum.mem_iff, eqmat, triUnit _ _ _ hscalar, ← spectrum.mem_iff]
    simp only [Set.mem_union, Set.mem_singleton_iff, hz, false_or, Set.mem_ofPred_eq]
    let u : ℂˣ := Units.mk0 ((2 : ℂ)⁻¹) (by norm_num)
    change z ∈ spectrum ℂ (u • Q) ↔ _
    rw [spectrum.unit_smul_eq_smul]
    change (∃ w ∈ spectrum ℂ Q, (u : ℂ) • w = z) ↔ _
    simp only [smul_eq_mul, show (↑u : ℂ) = 2⁻¹ from rfl, ← div_eq_inv_mul, eq_comm]
