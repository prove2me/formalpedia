-- Prove2me | solution 1 for IDPDilation.cramer_denominator_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:35:03.685132+00:00
-- url     : https://prove2.me/submissions/328bb06b-44b3-4d7c-a783-0f0ca712f9be

import Theorems.hex_c0.hex_03.Thm_FourBlockIP_Cor8_hadamard_subdeterminant_bound

open Matrix

theorem solution {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ)
    (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (b : Fin m → ℤ) (r : Fin k → Fin m) (c : Fin k → Fin n)
    (hk : k ≤ m) (hdet : (A.submatrix r c).det ≠ 0) (x : Fin k → ℚ)
    (hx : ∀ i, ∑ j, (A (r i) (c j) : ℚ) * x j = b (r i)) :
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (Real.sqrt m * (max Δ 1 : ℕ)) ^ m ∧
      ∃ z : Fin k → ℤ, ∀ j, (d : ℚ) * x j = z j := by
  set B : Matrix (Fin k) (Fin k) ℤ := A.submatrix r c with hB
  set b' : Fin k → ℤ := fun i => b (r i) with hb'
  set Bq : Matrix (Fin k) (Fin k) ℚ := B.map (Int.cast : ℤ → ℚ) with hBq
  have hdetq : Bq.det = (B.det : ℚ) := by
    have := RingHom.map_det (Int.castRingHom ℚ) B
    simp only [eq_intCast] at this
    rw [this]; rfl
  have hu : IsUnit Bq.det := by
    rw [hdetq]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hdet)
  -- Cramer: B (cramer B b') = det B • b'
  set z0 : Fin k → ℤ := cramer B b' with hz0
  have hcr : B *ᵥ z0 = B.det • b' := mulVec_cramer B b'
  have hcast : Bq *ᵥ (fun j => (z0 j : ℚ)) = fun i => (B.det : ℚ) * b' i := by
    ext i
    have := congrFun hcr i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this ⊢
    simp only [hBq, map_apply]
    exact_mod_cast this
  have hxv : Bq *ᵥ (fun j => (B.det : ℚ) * x j) = fun i => (B.det : ℚ) * b' i := by
    ext i
    simp only [mulVec, dotProduct, hBq, map_apply]
    have := hx i
    calc ∑ j, (B i j : ℚ) * ((B.det : ℚ) * x j) = (B.det : ℚ) * ∑ j, (A (r i) (c j) : ℚ) * x j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; simp [hB]; ring
      _ = (B.det : ℚ) * b' i := by rw [this]
  have hinj : ∀ v w : Fin k → ℚ, Bq *ᵥ v = Bq *ᵥ w → v = w := by
    intro v w h
    have h2 := congrArg (fun u => Bq⁻¹ *ᵥ u) h
    simpa [mulVec_mulVec, nonsing_inv_mul _ hu] using h2
  have heq : (fun j => (B.det : ℚ) * x j) = fun j => (z0 j : ℚ) :=
    hinj _ _ (hxv.trans hcast.symm)
  refine ⟨B.det.natAbs, ?_, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (by simpa using hdet)
  · have hbound := FourBlockIP.Cor8.hadamard_subdeterminant_bound Aᵀ Δ
      (fun i j => by simpa using hA j i) c r hk
    have ht : (Aᵀ.submatrix c r) = Bᵀ := by ext i j; simp [hB]
    rw [ht, det_transpose] at hbound
    have : ((B.det.natAbs : ℕ) : ℝ) = |((B.det : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this]; exact hbound
  · refine ⟨fun j => (if 0 ≤ B.det then 1 else -1) * z0 j, fun j => ?_⟩
    have hj := congrFun heq j
    have habs : ((B.det.natAbs : ℕ) : ℚ) = (if 0 ≤ B.det then 1 else -1) * (B.det : ℚ) := by
      rw [Nat.cast_natAbs]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · push Not at h; simp [abs_of_neg h]
    rw [habs, mul_assoc, hj]
    split_ifs <;> push_cast <;> ring
