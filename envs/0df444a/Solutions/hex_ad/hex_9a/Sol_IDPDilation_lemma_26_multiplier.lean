-- Prove2me | solution 1 for IDPDilation.lemma_26_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:22:01.613679+00:00
-- url     : https://prove2.me/submissions/07b6d8f8-c436-4904-b316-1e7200a3fa8c

import Mathlib
import Theorems.hex_51.hex_06.Thm_IDPDilation_lcm_Icc_le_sixteen_pow

namespace IDPDilation.L26MAux

theorem det_bound {d Δ : ℕ} (U : Matrix (Fin d) (Fin d) ℤ) (hU : ∀ i j, |U i j| ≤ (Δ : ℤ)) :
    |U.det| ≤ ((d.factorial * Δ ^ d : ℕ) : ℤ) := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := U) (x := (Δ : ℤ)) (fun i j => hU i j)
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

end IDPDilation.L26MAux

open Matrix IDPDilation.L26MAux in
theorem solution (d Δ : ℕ) : ∃ Ψ : ℕ, 0 < Ψ ∧ Ψ ≤ 16 ^ ((d * Δ) ^ d) ∧
    ∀ U : Matrix (Fin d) (Fin d) ℤ, (∀ i j, |U i j| ≤ (Δ : ℤ)) → U.det ≠ 0 →
      ∀ v : Fin d → ℤ,
        (∃ lam : Fin d → ℝ, (∀ j, 0 ≤ lam j) ∧ ∀ i, ∑ j, (U i j : ℝ) * lam j = v i) →
        ∃ μ : Fin d → ℕ, ∀ i, ∑ j, U i j * (μ j : ℤ) = (Ψ : ℤ) * v i := by
  set D := d.factorial * Δ ^ d with hD
  refine ⟨(Finset.Icc 1 D).lcm id, ?_, ?_, ?_⟩
  · apply Nat.pos_of_ne_zero
    rw [Ne, Finset.lcm_eq_zero_iff]
    simp
  · refine (IDPDilation.lcm_Icc_le_sixteen_pow D).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hD, mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow d)
  · intro U hU hdet v ⟨lam, hlam0, hlam⟩
    set Ψ := (Finset.Icc 1 D).lcm id with hΨ
    have hdvd : U.det ∣ (Ψ : ℤ) := by
      have h1 : U.det.natAbs ∣ Ψ := by
        apply Finset.dvd_lcm
        simp only [Finset.mem_Icc]
        refine ⟨Int.natAbs_pos.2 hdet, ?_⟩
        have := det_bound U hU
        rw [← Int.natCast_natAbs] at this
        exact_mod_cast this
      exact Int.natAbs_dvd_natAbs.1 (by simpa using h1)
    obtain ⟨q, hq⟩ := hdvd
    set w : Fin d → ℤ := q • (U.adjugate *ᵥ v) with hw
    have hUw : U *ᵥ w = (Ψ : ℤ) • v := by
      rw [hw, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, mul_comm q, ← hq]
    -- w / Ψ = lam over ℝ
    have hΨpos : (0 : ℝ) < Ψ := by
      have : 0 < Ψ := by
        apply Nat.pos_of_ne_zero; rw [hΨ, Ne, Finset.lcm_eq_zero_iff]; simp
      exact_mod_cast this
    let Ur : Matrix (Fin d) (Fin d) ℝ := U.map (Int.cast : ℤ → ℝ)
    have hUr : Ur.det ≠ 0 := by
      rw [show Ur.det = ((U.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) U).symm]
      exact_mod_cast hdet
    have heq : (fun j => (w j : ℝ) / Ψ) = lam := by
      by_contra hne
      have hz : Ur *ᵥ (fun j => (w j : ℝ) / Ψ - lam j) = 0 := by
        funext i
        have h1 := congrFun hUw i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
        simp only [Matrix.mulVec, dotProduct, Ur, Matrix.map_apply, Pi.zero_apply, mul_sub,
          Finset.sum_sub_distrib, hlam i]
        have h2 : ∑ x, (U i x : ℝ) * ((w x : ℝ) / Ψ) = (∑ x, (U i x : ℝ) * (w x : ℝ)) / Ψ := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [h2]
        have h3 : (∑ x, (U i x : ℝ) * (w x : ℝ)) = (Ψ : ℝ) * v i := by exact_mod_cast h1
        rw [h3]; field_simp; ring
      have := (Matrix.exists_mulVec_eq_zero_iff (M := Ur)).2
      by_cases h0 : (fun j => (w j : ℝ) / Ψ - lam j) = 0
      · apply hne; funext j; have := congrFun h0 j; simp at this; linarith
      · exact hUr ((Matrix.exists_mulVec_eq_zero_iff (M := Ur)).1 ⟨_, h0, hz⟩)
    have hw0 : ∀ j, 0 ≤ w j := by
      intro j
      have := congrFun heq j
      have h := hlam0 j
      rw [← this] at h
      have : (0 : ℝ) ≤ w j := by
        have := mul_nonneg h hΨpos.le
        rwa [div_mul_cancel₀ _ hΨpos.ne'] at this
      exact_mod_cast this
    refine ⟨fun j => (w j).toNat, fun i => ?_⟩
    have h1 := congrFun hUw i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => by rw [Int.toNat_of_nonneg (hw0 j)]
