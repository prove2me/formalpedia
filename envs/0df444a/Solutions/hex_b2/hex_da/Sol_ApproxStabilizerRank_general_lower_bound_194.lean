-- Prove2me | solution 1 for ApproxStabilizerRank.general_lower_bound_194
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wdaochen
-- created : 2026-12-15T23:31:16.952358+00:00
-- url     : https://prove2.me/submissions/3c11661c-128a-4165-b3be-6dd7700a1c70
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5f.hex_75.Thm_ApproxStabilizerRank_clifford_averaging_tensor_power
import Theorems.hex_56.hex_41.Thm_ApproxStabilizerRank_filtered_triangle_block_bound

open StabilizerRank ApproxStabilizerRank
open scoped BigOperators

-- At zero qubits the only coordinate is a multiple of the empty stabilizer.
private lemma rank_pos_empty (ψ : QState 0) (hne : ψ (fun _ => false) ≠ 0) :
    1 ≤ stabRank ψ := by
  unfold stabRank
  apply le_csInf
  · refine ⟨1, fun _ => ψ (fun _ => false), fun _ => zeroState 0, ?_, ?_⟩
    · intro j
      refine ⟨1, ⟨one_mem _, ?_⟩, ?_⟩
      · intro P hP
        simpa using hP
      · simp
    · intro x
      have hx : x = (fun _ => false) := Subsingleton.elim _ _
      simp [hx, zeroState]
  · rintro (_ | r) ⟨c, φ, _, h⟩
    · exact (hne (by simpa using h (fun _ => false))).elim
    · exact Nat.succ_pos _

theorem solution (n : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) (h₁ : δ < 1) :
    ∀ ψ : QState n,
      (∑ x : Bits n, ‖ψ x -
        (∏ j : Fin n, ((if x j then Complex.exp (Complex.I * (Real.pi : ℂ) / 4)
                         else (1 : ℂ)) / (Real.sqrt 2 : ℂ)))‖ ^ 2) ≤ δ ^ 2 →
      (1 - δ ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 194) ≤ (stabRank ψ : ℝ) := by
  intro ψ hψ
  have hp : 0 < 1 - δ ^ 2 := by nlinarith
  by_cases hn : n = 0
  · subst n
    have hne : ψ (fun _ => false) ≠ 0 := by
      intro hz
      have h := Finset.single_le_sum (f := fun x : Bits 0 => ‖ψ x - (1 : ℂ)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (fun _ => false))
      simp only [Finset.univ_eq_empty, Finset.prod_empty] at hψ
      have hc := h.trans hψ
      simp only [hz, zero_sub, norm_neg, norm_one, one_pow] at hc
      exact (not_le_of_gt (sub_pos.mp hp)) hc
    have hr : (1 : ℝ) ≤ stabRank ψ := by exact_mod_cast rank_pos_empty ψ hne
    rw [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    exact le_trans (sub_le_self _ (sq_nonneg _)) hr
  obtain ⟨N₀, hblock⟩ := filtered_triangle_block_bound
  let A := (1 - δ ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 194)
  have hA : 0 < A := by unfold A; positivity
  let r : ℝ := stabRank ψ
  have hr : 0 ≤ r := Nat.cast_nonneg _
  change A ≤ r
  by_contra! hbad
  have hratio : r / A < 1 := (div_lt_one hA).2 hbad
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 34 by norm_num) hratio
  -- Use a multiple large enough for both the spectral estimate and the strict gap.
  let k := 13968 * (N₀ + j + 1)
  have hk : 0 < k := by unfold k; omega
  have hN : N₀ ≤ n * k :=
    le_trans (show N₀ ≤ k by unfold k; omega) (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn))
  have hd : 13968 ∣ n * k := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨v, hv, he, hc⟩ := clifford_averaging_tensor_power n δ hδ h₁ ψ hψ k hk
  have hb := hblock (n * k) hN hd v hv he
  have hpow : A ^ k ≤ 34 * r ^ k := by
    unfold A
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Nat.cast_mul, mul_div_right_comm] at hb
    have ht := mul_le_mul_of_nonneg_left hb (pow_nonneg hp.le k)
    change (1 - δ ^ 2) ^ k * (stabRank v : ℝ) ≤ 17 * r ^ k at hc
    refine ht.trans ?_
    rw [mul_left_comm, show (34 : ℝ) = 2 * 17 by norm_num, mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  have hsmall : (r / A) ^ k < 1 / 34 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (div_nonneg hr hA.le) hratio.le
      (show j ≤ k by unfold k; omega)) hj
  rw [div_pow, div_lt_div_iff₀ (pow_pos hA k) (by norm_num : (0 : ℝ) < 34)] at hsmall
  rw [mul_comm (r ^ k), one_mul] at hsmall
  exact (not_lt_of_ge hpow) hsmall
