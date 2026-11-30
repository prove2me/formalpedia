-- Prove2me | solution 1 for HKOT23.TraceMoments.moment_transfer_tail
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-27T11:18:47.12631+00:00
-- url     : https://prove2.me/submissions/ea4466ae-d624-424a-99c2-0d1f19f1efcf

import Mathlib

set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.TraceMoments

theorem trace_power_eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (q : ℕ) :
    (Matrix.trace (A^q)).re=∑ i, (hA.eigenvalues i)^q := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow]
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.diagonal_pow, Matrix.trace, Function.comp_def, ← Complex.ofReal_pow]

theorem operator_norm_eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) : norm A=‖hA.eigenvalues‖ := by
  change ‖A‖=‖hA.eigenvalues‖
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Complex.norm_real] using norm_le_pi_norm hA.eigenvalues i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Complex.norm_real] using
      norm_le_pi_norm (fun i => (hA.eigenvalues i : ℂ)) i

theorem even_trace_bounds {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (p : ℕ) :
    norm A^(2*p) ≤ (Matrix.trace (A^(2*p))).re ∧
      (Matrix.trace (A^(2*p))).re ≤ (n:ℝ)*norm A^(2*p) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have heven (x : ℝ) : |x|^(2*p)=x^(2*p) := by rw [pow_mul, sq_abs, ← pow_mul]
  have hpos (i : Fin n) : 0 ≤ (hA.eigenvalues i)^(2*p) := by rw [pow_mul]; positivity
  rw [trace_power_eigenvalues A hA, operator_norm_eigenvalues A hA]
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => |hA.eigenvalues i|) Finset.univ_nonempty
  have hmaxnorm : ‖hA.eigenvalues‖=|hA.eigenvalues i| := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      intro j
      exact hmax j (Finset.mem_univ _)
    · simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i
  constructor
  · rw [hmaxnorm,heven]
    exact Finset.single_le_sum (fun j _ => hpos j) hi
  · calc
      _ ≤ ∑ _i : Fin n, ‖hA.eigenvalues‖^(2*p) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← heven]
        exact pow_le_pow_left₀ (abs_nonneg (hA.eigenvalues j))
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues j) _
      _ = _ := by simp

theorem weighted_operator_tail {Ω : Type*} [Fintype Ω] {n : ℕ} (hn : 0 < n)
    (weights : Ω → ℝ) (hweights : ∀ x, 0 ≤ weights x)
    (A : Ω → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ x, (A x).IsHermitian)
    (p : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑ x, if t < norm (A x) then weights x else 0) ≤
      (∑ x, weights x * (Matrix.trace ((A x)^(2*p))).re)/t^(2*p) := by
  classical
  apply (le_div_iff₀ (pow_pos ht _)).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have hb := (even_trace_bounds hn (A x) (hA x) p).1
  have htrace : 0 ≤ (Matrix.trace ((A x)^(2*p))).re :=
    (pow_nonneg (norm_nonneg _) _).trans hb
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ ht.le h.le _).trans hb) (hweights x)
  · simpa using mul_nonneg (hweights x) htrace

end HKOT23.TraceMoments

open HKOT23.TraceMoments

theorem solution {Ω : Type*} [Fintype Ω] {n : ℕ} (hn : 0 < n)
    (weights : Ω → ℝ) (hweights : ∀ x, 0 ≤ weights x)
    (A : Ω → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ x, (A x).IsHermitian)
    (p : ℕ) (t : ℝ) (ht : 0 < t) (reference error δ : ℝ)
    (hcomparison : |(∑ x, weights x * (Matrix.trace ((A x)^(2*p))).re)
      -reference| ≤ error)
    (hbudget : reference+error ≤ δ*t^(2*p)) :
    (∑ x, if t < ‖A x‖ then weights x else 0) ≤ δ := by
  calc
    _ ≤ (∑ x, weights x * (Matrix.trace ((A x)^(2*p))).re)/t^(2*p) :=
      weighted_operator_tail hn weights hweights A hA p t ht
    _ ≤ δ := by
      apply (div_le_iff₀ (pow_pos ht _)).mpr
      have h := (le_abs_self ((∑ x, weights x *
        (Matrix.trace ((A x)^(2*p))).re)-reference)).trans hcomparison
      linarith

