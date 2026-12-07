-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P95.matrixUnitSumInversion
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:18:11.943925+00:00
-- url     : https://prove2.me/submissions/955aa6a1-8277-49e3-a2bb-14a8c7df6885

import Definitions.hex_ad.hex_c6.Def_QAlgorithms_Papers_Independent_Intake100_P95

open QAlgorithms.Papers.Independent.Intake100.P95

/-- Conjugating a matrix unit by a diagonal matrix scales it by `d i * conj (d j)`. -/
theorem localRev_adj_diagonal_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (i j : ι) :
    adjointConjugation (Matrix.diagonal d) (Matrix.single i j (1 : ℂ)) =
      (d i * star (d j)) • Matrix.single i j (1 : ℂ) := by
  unfold adjointConjugation
  ext a b
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp [h]

/-- The Kronecker product of diagonal one-qubit matrices is diagonal. -/
theorem localRev_kronAll_diagonal {n : ℕ} (f : Fin n → Bool → ℂ) :
    QAlgorithms.kronAll (fun q => Matrix.diagonal (f q)) =
      Matrix.diagonal (fun b : QAlgorithms.Qubits n => ∏ q, f q (b q)) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, y q ≠ z q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

/-- `individualZRotation` as an explicit diagonal matrix. -/
theorem localRev_individualZRotation_eq {n : ℕ} (phi : Fin n → ℝ) :
    individualZRotation phi = Matrix.diagonal (fun b : QAlgorithms.Qubits n =>
      ∏ l, if b l then Complex.exp (Complex.I * (phi l : ℂ) / 2)
        else Complex.exp (-Complex.I * (phi l : ℂ) / 2)) := by
  unfold individualZRotation QAlgorithms.Papers.Independent.Next46.P21.zRotation
    QAlgorithms.Papers.Independent.Next46.P21.zPhase
  exact localRev_kronAll_diagonal _

/-- The diagonal entry of `individualZRotation` is `exp (-i Σ_l s_l φ_l)` with `s_l = ∓1/2`. -/
theorem localRev_zdiag_entry {n : ℕ} (phi : Fin n → ℝ) (b : QAlgorithms.Qubits n) :
    (∏ l, if b l then Complex.exp (Complex.I * (phi l : ℂ) / 2)
        else Complex.exp (-Complex.I * (phi l : ℂ) / 2)) =
      Complex.exp (-Complex.I *
        ((∑ l, (if b l then (-1 / 2 : ℝ) else 1 / 2) * phi l : ℝ) : ℂ)) := by
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs <;> congr 1 <;> push_cast <;> ring

theorem solution {n m : ℕ} (hn : 0 < n)
    (i j : Fin m → QAlgorithms.Qubits n) (hij : ∀ a, i a ≠ j a)
    (c : Fin m → ℂ) (phi : Fin n → ℝ)
    (hphi : ∀ a, OddPi (∑ l, entryOrder (i a) (j a) l * phi l)) :
    adjointConjugation (individualZRotation phi) (matrixUnitSum i j c) = -matrixUnitSum i j c := by
  have hunit : ∀ a, adjointConjugation (individualZRotation phi)
      (Matrix.single (i a) (j a) (1 : ℂ)) = -Matrix.single (i a) (j a) (1 : ℂ) := by
    intro a
    rw [localRev_individualZRotation_eq, localRev_adj_diagonal_single,
      localRev_zdiag_entry, localRev_zdiag_entry, Complex.star_def, ← Complex.exp_conj,
      ← Complex.exp_add]
    obtain ⟨z, hz⟩ := hphi a
    have hsum : (∑ l, (if i a l then (-1 / 2 : ℝ) else 1 / 2) * phi l) -
        (∑ l, (if j a l then (-1 / 2 : ℝ) else 1 / 2) * phi l) = (2 * (z : ℝ) + 1) * Real.pi := by
      rw [← hz, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold entryOrder; ring
    have hexp : -Complex.I * ((∑ l, (if i a l then (-1 / 2 : ℝ) else 1 / 2) * phi l : ℝ) : ℂ) +
        (starRingEnd ℂ) (-Complex.I *
          ((∑ l, (if j a l then (-1 / 2 : ℝ) else 1 / 2) * phi l : ℝ) : ℂ)) =
        -(((2 * (z : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I := by
      rw [← hsum, map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I]
      push_cast; ring
    rw [hexp, show -(((2 * (z : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I =
        ((-(2 * z + 1) : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [show (-(2 * z + 1) : ℤ) = 2 * (-z - 1) + 1 by ring, zpow_add₀ (by norm_num), zpow_mul]
    simp
  unfold matrixUnitSum adjointConjugation at *
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hunit a, smul_neg]
