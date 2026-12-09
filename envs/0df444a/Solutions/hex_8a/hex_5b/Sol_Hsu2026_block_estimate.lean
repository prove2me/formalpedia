-- Prove2me | solution 1 for Hsu2026.block_estimate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:42:41.891926+00:00
-- url     : https://prove2.me/submissions/bb0b841d-1a6b-49e0-a41d-14c7dc9d1392

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

lemma be_row_le {n : ℕ} (A B : Mat n) (i : Fin n) : l1norm (A i - B i) ≤ rowDist A B := by
  unfold rowDist
  exact le_ciSup (Set.finite_range fun i => l1norm (A i - B i)).bddAbove i

lemma be_cross {n : ℕ} (p q : Fin n → ℝ) (hp : IsProbRow p) (hq : IsProbRow q) :
    ∑ l, |p l - q l| = 2 - 2 * overlap p q := by
  have key : ∀ j, |p j - q j| = p j + q j - 2 * min (p j) (q j) := by
    intro j
    rcases le_total (p j) (q j) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  unfold overlap
  simp_rw [key]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]
  ring

theorem solution {n : ℕ} {μ ν : Fin n → ℝ} (hμ : IsProbRow μ) (hν : IsProbRow ν)
    {A B : Mat n} (hA : IsStochastic A) (hB : IsStochastic B) {a lam : ℝ}
    (ha : ∀ i j, a ≤ overlap (A i) (B j))
    (hsens : rowDist A B ≤ lam * l1norm (μ - ν)) :
    l1norm (Matrix.vecMul μ A - Matrix.vecMul ν B) ≤
      (1 - a + lam * (1 - l1norm (μ - ν) / 2)) * l1norm (μ - ν) := by
  set m : Fin n → ℝ := fun i => min (μ i) (ν i) with hm
  set p : Fin n → ℝ := fun i => μ i - m i with hp
  set q : Fin n → ℝ := fun i => ν i - m i with hq
  have hp0 : ∀ i, 0 ≤ p i := fun i => by simp [hp, hm]
  have hq0 : ∀ i, 0 ≤ q i := fun i => by simp [hq, hm]
  have hm0 : ∀ i, 0 ≤ m i := fun i => le_min (hμ.1 i) (hν.1 i)
  have habs : ∀ i, |(μ - ν) i| = p i + q i := by
    intro i
    simp only [Pi.sub_apply, hp, hq, hm]
    rcases le_total (μ i) (ν i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  set s := ∑ i, p i with hs
  have hsq : ∑ i, q i = s := by
    have h1 : ∑ i, q i = ∑ i, ν i - ∑ i, m i := by simp [hq, Finset.sum_sub_distrib]
    have h2 : s = ∑ i, μ i - ∑ i, m i := by simp [hs, hp, Finset.sum_sub_distrib]
    rw [h1, h2, hμ.2, hν.2]
  have hD : l1norm (μ - ν) = 2 * s := by
    unfold l1norm; simp_rw [habs]; rw [Finset.sum_add_distrib, hsq, ← hs]; ring
  have hsm : ∑ i, m i = 1 - s := by
    have h2 : s = ∑ i, μ i - ∑ i, m i := by simp [hs, hp, Finset.sum_sub_distrib]
    rw [hμ.2] at h2; linarith
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => hp0 i
  have hs1 : s ≤ 1 := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hm0 i
    linarith
  set R := rowDist A B with hR
  set Y := ∑ l, |∑ i, p i * A i l - ∑ j, q j * B j l| with hY
  -- decomposition of each coordinate
  have hcoord : ∀ l, (Matrix.vecMul μ A - Matrix.vecMul ν B) l =
      ∑ i, m i * (A i l - B i l) + (∑ i, p i * A i l - ∑ j, q j * B j l) := by
    intro l
    simp only [Pi.sub_apply, Matrix.vecMul, dotProduct]
    have e1 : ∀ i, μ i = m i + p i := fun i => by simp [hp]
    have e2 : ∀ i, ν i = m i + q i := fun i => by simp [hq]
    simp_rw [e1, e2, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hbound1 : l1norm (Matrix.vecMul μ A - Matrix.vecMul ν B) ≤ (1 - s) * R + Y := by
    unfold l1norm
    simp_rw [hcoord]
    calc ∑ l, |∑ i, m i * (A i l - B i l) + (∑ i, p i * A i l - ∑ j, q j * B j l)|
        ≤ ∑ l, (∑ i, m i * |A i l - B i l| + |∑ i, p i * A i l - ∑ j, q j * B j l|) := by
          apply Finset.sum_le_sum; intro l _
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro i _
          rw [abs_mul, abs_of_nonneg (hm0 i)]
      _ = ∑ i, m i * l1norm (A i - B i) + Y := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl; intro i _
          rw [l1norm, Finset.mul_sum]; rfl
      _ ≤ ∑ i, m i * R + Y := by
          gcongr with i
          · exact hm0 i
          · exact be_row_le A B i
      _ = (1 - s) * R + Y := by rw [← Finset.sum_mul, hsm]
  have hY : Y ≤ s * (2 - 2 * a) := by
    rcases eq_or_lt_of_le hs0 with h0 | hpos
    · have hp' : ∀ i, p i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp0 i)).1 h0.symm i (Finset.mem_univ _)
      have hq' : ∀ i, q i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hq0 i)).1 (hsq.trans h0.symm) i
          (Finset.mem_univ _)
      simp [hY, hp', hq', ← h0]
    · have hkey : ∀ l, s * (∑ i, p i * A i l - ∑ j, q j * B j l) =
          ∑ i, ∑ j, p i * q j * (A i l - B j l) := by
        intro l
        have : ∑ i, ∑ j, p i * q j * (A i l - B j l) =
            (∑ i, p i * A i l) * (∑ j, q j) - (∑ i, p i) * (∑ j, q j * B j l) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          ring
        rw [this, hsq, ← hs]; ring
      have hsY : s * Y ≤ s * (s * (2 - 2 * a)) := by
        calc s * Y = ∑ l, |s * (∑ i, p i * A i l - ∑ j, q j * B j l)| := by
              rw [hY, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro l _
              rw [abs_mul, abs_of_nonneg hs0]
          _ = ∑ l, |∑ i, ∑ j, p i * q j * (A i l - B j l)| := by simp_rw [hkey]
          _ ≤ ∑ l, ∑ i, ∑ j, p i * q j * |A i l - B j l| := by
              apply Finset.sum_le_sum; intro l _
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              apply Finset.sum_le_sum; intro i _
              refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
              apply Finset.sum_congr rfl; intro j _
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 i) (hq0 j))]
          _ = ∑ i, ∑ j, p i * q j * (2 - 2 * overlap (A i) (B j)) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _
              rw [← Finset.mul_sum]
              have hAi : IsProbRow (A i) := ⟨fun l => hA.1 i l, hA.2 i⟩
              have hBj : IsProbRow (B j) := ⟨fun l => hB.1 j l, hB.2 j⟩
              rw [be_cross _ _ hAi hBj]
          _ ≤ ∑ i, ∑ j, p i * q j * (2 - 2 * a) := by
              gcongr with i _ j _
              · exact mul_nonneg (hp0 i) (hq0 j)
              · exact ha i j
          _ = s * (s * (2 - 2 * a)) := by
              have : ∀ i, ∑ j, p i * q j * (2 - 2 * a) = p i * (s * (2 - 2 * a)) := by
                intro i
                rw [← hsq, Finset.sum_mul, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _; ring
              simp_rw [this]
              rw [← Finset.sum_mul, ← hs]
      exact le_of_mul_le_mul_left hsY hpos
  rw [hD]
  rw [hD] at hsens
  have hR0 : R ≤ lam * (2 * s) := hsens
  have h1s : 0 ≤ 1 - s := by linarith
  have := mul_le_mul_of_nonneg_left hR0 h1s
  nlinarith
