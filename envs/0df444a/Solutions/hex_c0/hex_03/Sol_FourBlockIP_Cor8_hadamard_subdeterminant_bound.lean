-- Prove2me | solution 1 for FourBlockIP.Cor8.hadamard_subdeterminant_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:32:33.965531+00:00
-- url     : https://prove2.me/submissions/9014ee0c-0a89-401c-8138-d6b65bad167a

import Theorems.hex_6e.hex_39.Thm_FourBlockIP_Cor8_hadamard_inequality

open Matrix

theorem solution {m N k : ℕ} (A : Matrix (Fin m) (Fin N) ℤ) (Δ : ℕ)
    (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (r : Fin k → Fin m) (c : Fin k → Fin N) (hk : k ≤ N) :
    |(((A.submatrix r c).det : ℤ) : ℝ)| ≤ (Real.sqrt N * (max Δ 1 : ℕ)) ^ N := by
  set D : ℝ := ((max Δ 1 : ℕ) : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast le_max_right Δ 1
  let M : Matrix (Fin k) (Fin k) ℝ := fun i j => (A (r i) (c j) : ℝ)
  have hM : M.det = (((A.submatrix r c).det : ℤ) : ℝ) := by
    have := RingHom.map_det (Int.castRingHom ℝ) (A.submatrix r c)
    simp only [eq_intCast] at this
    rw [this]
    rfl
  have hent : ∀ i j, |M i j| ≤ D := by
    intro i j
    have h := hA (r i) (c j)
    have : |(A (r i) (c j) : ℝ)| ≤ (Δ : ℝ) := by exact_mod_cast h
    calc |M i j| = |(A (r i) (c j) : ℝ)| := rfl
      _ ≤ Δ := this
      _ ≤ D := by rw [hD]; exact_mod_cast le_max_left Δ 1
  have hrow : ∀ i, Real.sqrt (∑ j, M i j ^ 2) ≤ Real.sqrt k * D := by
    intro i
    have hs : ∑ j, M i j ^ 2 ≤ (k : ℝ) * D ^ 2 := by
      calc ∑ j, M i j ^ 2 ≤ ∑ _j : Fin k, D ^ 2 := by
            apply Finset.sum_le_sum
            intro j _
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hent i j) 2
        _ = (k : ℝ) * D ^ 2 := by simp
    calc Real.sqrt (∑ j, M i j ^ 2) ≤ Real.sqrt ((k : ℝ) * D ^ 2) := Real.sqrt_le_sqrt hs
      _ = Real.sqrt k * D := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  have h1 : |M.det| ≤ (Real.sqrt k * D) ^ k := by
    calc |M.det| ≤ ∏ i, Real.sqrt (∑ j, M i j ^ 2) := FourBlockIP.Cor8.hadamard_inequality M
      _ ≤ ∏ _i : Fin k, (Real.sqrt k * D) :=
          Finset.prod_le_prod (fun i _ => Real.sqrt_nonneg _) (fun i _ => hrow i)
      _ = (Real.sqrt k * D) ^ k := by simp
  have h2 : (Real.sqrt k * D) ^ k ≤ (Real.sqrt N * D) ^ k := by
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have h3 : (Real.sqrt N * D) ^ k ≤ (Real.sqrt N * D) ^ N := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · have : k = 0 := by omega
      subst this; subst hN; simp
    · apply pow_le_pow_right₀ _ hk
      have : (1 : ℝ) ≤ Real.sqrt N := by
        rw [Real.one_le_sqrt]; exact_mod_cast hN
      nlinarith
  rw [← hM]
  linarith
