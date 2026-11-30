-- Prove2me | solution 1 for Auto.aux_symmetric_exponent_conditions
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:22:27.661097+00:00
-- url     : https://prove2.me/submissions/45a2060c-6908-489a-a26c-b25e296422b6

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{n : ℕ} (hn : 2 ≤ n) :
    (∀ _i : Fin n, 1 ≤ (2 * n : ℝ≥0∞)) ∧
      (∑ _i : Fin n, ((2 * n : ℝ≥0∞)⁻¹).toReal) = 1 / 2 ∧
        ∀ I : Finset (Fin n), I.Nonempty →
          (2 : ℝ) ^ I.card / (2 : ℝ) ^ (n + 1) ≤
            ∑ _i ∈ I, ((2 * n : ℝ≥0∞)⁻¹).toReal := by
  have key : ∀ m j : ℕ, 1 ≤ j → (j + m) * 2 ^ j ≤ j * 2 ^ (j + m) := by
    intro m
    induction m with
    | zero => intro j _; simp
    | succ m ih =>
      intro j hj
      have := ih j hj
      have h2 : 2 ^ (j + (m + 1)) = 2 * 2 ^ (j + m) := by rw [← add_assoc, pow_succ]; ring
      rw [h2]
      have : (j + (m + 1)) * 2 ^ j ≤ 2 * ((j + m) * 2 ^ j) := by
        have hp : 0 < 2 ^ j := by positivity
        nlinarith
      nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hval : ((2 * n : ℝ≥0∞)⁻¹).toReal = 1 / (2 * n) := by
    rw [ENNReal.toReal_inv]; norm_num
  refine ⟨fun _ => ?_, ?_, ?_⟩
  · have : (1 : ℝ≥0∞) ≤ 2 * n := by
      have : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ n by omega)
      calc (1 : ℝ≥0∞) ≤ n := this
        _ ≤ 2 * n := by
          calc (n : ℝ≥0∞) = 1 * n := (one_mul _).symm
            _ ≤ 2 * n := by gcongr; norm_num
    exact this
  · rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro I hI
    rw [hval, Finset.sum_const, nsmul_eq_mul]
    have hk1 : 1 ≤ I.card := Finset.card_pos.mpr hI
    have hkn : I.card ≤ n := by simpa using Finset.card_le_univ I
    obtain ⟨m, hm⟩ : ∃ m, n = I.card + m := ⟨n - I.card, by omega⟩
    have hk := key m I.card hk1
    rw [← hm] at hk
    have hkR : (n : ℝ) * 2 ^ I.card ≤ (I.card : ℝ) * 2 ^ n := by exact_mod_cast hk
    rw [div_le_iff₀ (by positivity), pow_succ]
    field_simp
    nlinarith
