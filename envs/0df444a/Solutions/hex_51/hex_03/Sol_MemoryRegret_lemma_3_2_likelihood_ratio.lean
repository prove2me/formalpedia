-- Prove2me | solution 1 for MemoryRegret.lemma_3_2_likelihood_ratio
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:39:59.353763+00:00
-- url     : https://prove2.me/submissions/4f064169-a3ed-4b17-b469-4ab1722b84b4

import Mathlib
import Definitions.hex_ae.hex_de.Def_MemoryRegret_IsProbVec
import Definitions.hex_1f.hex_18.Def_MemoryRegret_sgn
import Definitions.hex_05.hex_38.Def_MemoryRegret_berBlock

open MemoryRegret

namespace MemoryRegretAux

theorem tanh_sub (α β : ℝ) (hβ : 0 ≤ β) (hαβ : β ≤ α) (d : ℕ) :
    β ^ d ≤ α ^ d ∧ (α + β) * (α ^ d - β ^ d) ≤ d * (α - β) * (α ^ d + β ^ d) := by
  have hα : 0 ≤ α := le_trans hβ hαβ
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨h1, h2⟩ := ih
    have hpow : β ^ (d + 1) ≤ α ^ (d + 1) := pow_le_pow_left₀ hβ hαβ _
    refine ⟨hpow, ?_⟩
    have hS : 0 ≤ α ^ d + β ^ d := by positivity
    have hD : 0 ≤ α ^ d - β ^ d := by linarith
    have hab : 0 ≤ α - β := by linarith
    have e1 : 2 * (α ^ (d + 1) - β ^ (d + 1)) =
        (α + β) * (α ^ d - β ^ d) + (α - β) * (α ^ d + β ^ d) := by ring
    have e2 : 2 * (α ^ (d + 1) + β ^ (d + 1)) =
        (α + β) * (α ^ d + β ^ d) + (α - β) * (α ^ d - β ^ d) := by ring
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    push_cast
    have k1 : (α + β) * ((α + β) * (α ^ d - β ^ d)) ≤
        (α + β) * (d * (α - β) * (α ^ d + β ^ d)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have k2 : 0 ≤ (d + 1) * (α - β) * ((α - β) * (α ^ d - β ^ d)) := by positivity
    have L : (α + β) * (2 * (α ^ (d + 1) - β ^ (d + 1))) =
        (α + β) * ((α + β) * (α ^ d - β ^ d)) + (α + β) * ((α - β) * (α ^ d + β ^ d)) := by
      rw [e1]; ring
    have R : ((d : ℝ) + 1) * (α - β) * (2 * (α ^ (d + 1) + β ^ (d + 1))) =
        (α + β) * (d * (α - β) * (α ^ d + β ^ d)) + (α + β) * ((α - β) * (α ^ d + β ^ d)) +
          (d + 1) * (α - β) * ((α - β) * (α ^ d - β ^ d)) := by
      rw [e2]; ring
    linarith

theorem diff_bound (α β : ℝ) (hβ : 0 ≤ β) (hαβ : β ≤ α) (k j : ℕ) :
    (α + β) * |α ^ k * β ^ j - α ^ j * β ^ k| ≤
      |(k : ℝ) - j| * (α - β) * (α ^ k * β ^ j + α ^ j * β ^ k) := by
  have hα : 0 ≤ α := le_trans hβ hαβ
  have key : ∀ j d : ℕ, (α + β) * |α ^ (j + d) * β ^ j - α ^ j * β ^ (j + d)| ≤
      (d : ℝ) * (α - β) * (α ^ (j + d) * β ^ j + α ^ j * β ^ (j + d)) := by
    intro j d
    obtain ⟨h1, h2⟩ := tanh_sub α β hβ hαβ d
    have e1 : α ^ (j + d) * β ^ j - α ^ j * β ^ (j + d) = (α * β) ^ j * (α ^ d - β ^ d) := by
      rw [pow_add, pow_add, mul_pow]; ring
    have e2 : α ^ (j + d) * β ^ j + α ^ j * β ^ (j + d) = (α * β) ^ j * (α ^ d + β ^ d) := by
      rw [pow_add, pow_add, mul_pow]; ring
    have h0 : 0 ≤ (α * β) ^ j := by positivity
    rw [e1, e2, abs_of_nonneg (mul_nonneg h0 (by linarith))]
    have := mul_le_mul_of_nonneg_left h2 h0
    nlinarith
  rcases le_total j k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := key j d
    have e : |((j + d : ℕ) : ℝ) - j| = d := by
      push_cast
      rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [e]
    exact this
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := key k d
    have e : |(k : ℝ) - ((k + d : ℕ) : ℝ)| = d := by
      push_cast
      rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [e, abs_sub_comm, add_comm (α ^ k * β ^ (k + d))]
    exact this

theorem ber_false {m : ℕ} (ε : ℝ) (c : Fin m → Bool) :
    berBlock ε false c = (1 / 2 + ε) ^ numZeros c * (1 / 2 - ε) ^ numOnes c := by
  unfold berBlock numZeros numOnes
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  congr 1
  ext i
  simp

theorem ber_true {m : ℕ} (ε : ℝ) (c : Fin m → Bool) :
    berBlock ε true c = (1 / 2 + ε) ^ numOnes c * (1 / 2 - ε) ^ numZeros c := by
  unfold berBlock numZeros numOnes
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  congr 1
  ext i
  simp

theorem zeros_add_ones {m : ℕ} (c : Fin m → Bool) : numZeros c + numOnes c = m := by
  unfold numZeros numOnes
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have : ∀ i : Fin m, ((if c i = false then 1 else 0) + (if c i = true then 1 else 0) : ℕ) = 1 := by
    intro i
    cases c i <;> simp
  simp [this]

end MemoryRegretAux

theorem solution {X ι : Type} [Fintype ι] (hyp : ι → X → Bool) (P : ι → ℝ) (hP : IsProbVec P)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) (C : ℝ) (hC : 2 < C) (m : ℕ) (b' : Fin m → Bool)
    (hb' : |2 * (numZeros b' : ℝ) - m| < C * Real.sqrt m) (x : X) :
    |(∑ i, P i * berBlock ε (hyp i x) b') / blockLabelLaw ε b' - 1| ≤
      |∑ i, P i * sgn (hyp i x)| * (2 * C * ε * Real.sqrt m) := by
  open MemoryRegretAux in
  obtain ⟨hP0, hP1⟩ := hP
  set k := numZeros b' with hk
  set j := numOnes b' with hj
  have hkj : k + j = m := zeros_add_ones b'
  set A := berBlock ε false b' with hA
  set B := berBlock ε true b' with hB
  have hα : (0 : ℝ) < 1 / 2 + ε := by linarith
  have hβ : (0 : ℝ) < 1 / 2 - ε := by linarith
  have hAe : A = (1 / 2 + ε) ^ k * (1 / 2 - ε) ^ j := ber_false ε b'
  have hBe : B = (1 / 2 + ε) ^ j * (1 / 2 - ε) ^ k := ber_true ε b'
  have hApos : 0 < A := by rw [hAe]; positivity
  have hBpos : 0 < B := by rw [hBe]; positivity
  have hpt : ∀ i, berBlock ε (hyp i x) b' = (A + B) / 2 + sgn (hyp i x) * ((A - B) / 2) := by
    intro i
    cases h : hyp i x
    · simp only [sgn]; rw [← hA]; simp; ring
    · simp only [sgn]; rw [← hB]; simp; ring
  have hsum : ∑ i, P i * berBlock ε (hyp i x) b' =
      (A + B) / 2 + (∑ i, P i * sgn (hyp i x)) * ((A - B) / 2) := by
    have e : ∀ i, P i * berBlock ε (hyp i x) b' =
        P i * ((A + B) / 2) + P i * sgn (hyp i x) * ((A - B) / 2) := fun i => by rw [hpt]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, hP1]
    ring
  have hlaw : blockLabelLaw ε b' = (A + B) / 2 := by unfold blockLabelLaw; ring
  have hdb := diff_bound (1 / 2 + ε) (1 / 2 - ε) hβ.le (by linarith) k j
  rw [← hAe, ← hBe] at hdb
  have hsum1 : (1 / 2 + ε) + (1 / 2 - ε) = 1 := by ring
  have hdiff : (1 / 2 + ε) - (1 / 2 - ε) = 2 * ε := by ring
  rw [hsum1, hdiff, one_mul] at hdb
  have hkm : |(k : ℝ) - j| < C * Real.sqrt m := by
    have : (2 : ℝ) * k - m = k - j := by
      have : (m : ℝ) = k + j := by exact_mod_cast hkj.symm
      rw [this]; ring
    rwa [this] at hb'
  have hAB : |A - B| ≤ 2 * C * ε * Real.sqrt m * (A + B) := by
    have h1 : |(k : ℝ) - j| * (2 * ε) * (A + B) ≤ C * Real.sqrt m * (2 * ε) * (A + B) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_right hkm.le (by linarith)
    linarith
  rw [hsum, hlaw]
  have e : ((A + B) / 2 + (∑ i, P i * sgn (hyp i x)) * ((A - B) / 2)) / ((A + B) / 2) - 1 =
      (∑ i, P i * sgn (hyp i x)) * ((A - B) / (A + B)) := by
    have : A + B ≠ 0 := by linarith
    field_simp
    ring
  rw [e, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_div, abs_of_pos (by linarith : 0 < A + B), div_le_iff₀ (by linarith)]
  exact hAB
