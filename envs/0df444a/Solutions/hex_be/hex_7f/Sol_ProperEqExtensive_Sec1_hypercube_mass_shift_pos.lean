-- Prove2me | solution 1 for ProperEqExtensive.Sec1.hypercube_mass_shift_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:29:02.592091+00:00
-- url     : https://prove2.me/submissions/e794f3ad-b3bc-429a-80cc-fba289035934

import Mathlib

namespace ProperEqExtensive.HMP

theorem main (d : ℕ) (e : ℝ) (he : 0 < e) (he2 : e ≤ 1 / 2)
    (η : Finset (Fin d) → ℝ)
    (hη : ∀ A : Finset (Fin d), 2 ≤ A.card → 0 < η A ∧ ∀ i ∈ A, η A ≤ e ^ ((i : ℕ) + 1) / 2 ^ (d + 1))
    (lam : Finset (Fin d) → ℝ)
    (hlam : ∀ A, lam A =
      (if 2 ≤ A.card then η A else 0)
        - ∑ i, (if A = {i} then
            (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => i ∈ B ∧ 2 ≤ B.card), η B)
              - e ^ ((i : ℕ) + 1)
            else 0)
        + (if A = ∅ then
            1 - ∑ i : Fin d, e ^ ((i : ℕ) + 1) + ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => 2 ≤ B.card),
              ((B.card : ℝ) - 1) * η B
            else 0)) :
    ∀ A, 0 < lam A := by
  intro A
  rw [hlam]
  by_cases h2 : 2 ≤ A.card
  · have hne : ∀ i : Fin d, A ≠ {i} := by
      intro i h; rw [h, Finset.card_singleton] at h2; omega
    have hA0 : A ≠ ∅ := by intro h; rw [h, Finset.card_empty] at h2; omega
    simp only [h2, if_true, hne, if_false, Finset.sum_const_zero, hA0]
    simpa using (hη A h2).1
  · simp only [h2, if_false]
    by_cases hA0 : A = ∅
    · subst hA0
      have hne : ∀ i : Fin d, (∅ : Finset (Fin d)) ≠ {i} := fun i h =>
        (Finset.singleton_ne_empty i) h.symm
      simp only [hne, if_false, Finset.sum_const_zero, if_true]
      have hgeo : ∑ i : Fin d, e ^ ((i : ℕ) + 1) < 1 := by
        have hle : ∑ i : Fin d, e ^ ((i : ℕ) + 1) ≤ ∑ i : Fin d, (1 / 2 : ℝ) ^ ((i : ℕ) + 1) :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ he.le he2 _
        have hg : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2) ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; ring
        rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (i + 1)), hg] at hle
        have : (0 : ℝ) < (1 / 2) ^ d := by positivity
        linarith
      have hnn : 0 ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => 2 ≤ B.card),
          ((B.card : ℝ) - 1) * η B := by
        refine Finset.sum_nonneg fun B hB => ?_
        have hc := (Finset.mem_filter.1 hB).2
        have : (1 : ℝ) ≤ B.card := by exact_mod_cast (by omega : 1 ≤ B.card)
        exact mul_nonneg (by linarith) (hη B hc).1.le
      linarith
    · simp only [hA0, if_false, add_zero, zero_sub]
      have hc1 : A.card = 1 := by
        have : A.card ≠ 0 := fun h => hA0 (Finset.card_eq_zero.1 h)
        omega
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hc1
      rw [Finset.sum_eq_single j (fun i _ hij => by
        rw [if_neg]; intro h; exact hij (Finset.singleton_inj.1 h).symm) (by simp), if_pos rfl]
      have hS : ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => j ∈ B ∧ 2 ≤ B.card), η B ≤
          e ^ ((j : ℕ) + 1) / 2 := by
        calc _ ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => j ∈ B ∧ 2 ≤ B.card),
              e ^ ((j : ℕ) + 1) / 2 ^ (d + 1) :=
              Finset.sum_le_sum fun B hB => by
                have hB' := (Finset.mem_filter.1 hB).2
                exact (hη B hB'.2).2 j hB'.1
          _ ≤ ∑ B : Finset (Fin d), e ^ ((j : ℕ) + 1) / 2 ^ (d + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => by positivity)
          _ = e ^ ((j : ℕ) + 1) / 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast
              field_simp
              ring
      have : 0 < e ^ ((j : ℕ) + 1) := by positivity
      linarith

end ProperEqExtensive.HMP

theorem solution (d : ℕ) (e : ℝ) (he : 0 < e) (he2 : e ≤ 1 / 2)
    (η : Finset (Fin d) → ℝ)
    (hη : ∀ A : Finset (Fin d), 2 ≤ A.card → 0 < η A ∧ ∀ i ∈ A, η A ≤ e ^ ((i : ℕ) + 1) / 2 ^ (d + 1))
    (lam : Finset (Fin d) → ℝ)
    (hlam : ∀ A, lam A =
      (if 2 ≤ A.card then η A else 0)
        - ∑ i, (if A = {i} then
            (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => i ∈ B ∧ 2 ≤ B.card), η B)
              - e ^ ((i : ℕ) + 1)
            else 0)
        + (if A = ∅ then
            1 - ∑ i : Fin d, e ^ ((i : ℕ) + 1) + ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin d) => 2 ≤ B.card),
              ((B.card : ℝ) - 1) * η B
            else 0)) :
    ∀ A, 0 < lam A :=
  ProperEqExtensive.HMP.main d e he he2 η hη lam hlam
