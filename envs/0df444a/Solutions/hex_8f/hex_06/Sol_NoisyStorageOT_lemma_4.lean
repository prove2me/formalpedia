-- Prove2me | solution 1 for NoisyStorageOT.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:16:00.001034+00:00
-- url     : https://prove2.me/submissions/28605b47-5654-4f9a-838d-eeb49648bd0b

import Mathlib

open Matrix
open scoped Kronecker ComplexOrder

theorem w14_NoisyStorageOT_lemma_4_lam : (1/2 : ℝ) ^ Real.logb 2 (4 / 3) = 3 / 4 := by
  have h : (1/2 : ℝ) = (2:ℝ)⁻¹ := by norm_num
  rw [h, Real.inv_rpow (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem w14_NoisyStorageOT_lemma_4_lam_bd :
    0 ≤ Real.logb 2 (4 / 3) ∧ Real.logb 2 (4 / 3) ≤ 1 := by
  constructor
  · exact Real.logb_nonneg (by norm_num) (by norm_num)
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num

theorem w14_NoisyStorageOT_lemma_4_key (q : ℝ) (h1 : 1 / 2 ≤ q) (h2 : q ≤ 1) :
    (1 + q) / 2 ≤ q ^ Real.logb 2 (4 / 3) := by
  obtain ⟨l0, l1⟩ := w14_NoisyStorageOT_lemma_4_lam_bd
  have hc := Real.concaveOn_rpow l0 l1
  have := hc.2 (show (1/2:ℝ) ∈ Set.Ici 0 by simp) (show (1:ℝ) ∈ Set.Ici 0 by simp)
    (show 0 ≤ 2 * (1 - q) by linarith) (show 0 ≤ 2 * q - 1 by linarith) (by ring)
  simp only [smul_eq_mul] at this
  rw [w14_NoisyStorageOT_lemma_4_lam, Real.one_rpow] at this
  have e : 2 * (1 - q) * (1 / 2) + (2 * q - 1) * 1 = q := by ring
  rw [e] at this
  linarith

theorem solution (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (q : Fin n → ℝ)
    (hq : ∀ i, 1 / 2 ≤ q i ∧ q i ≤ 1) (hprod : ∏ i, q i ≤ p ^ n) :
    (1 / 2 ^ n : ℝ) * ∏ i, (1 + q i) ≤ p ^ (Real.logb 2 (4 / 3) * (n : ℝ)) := by
  obtain ⟨l0, l1⟩ := w14_NoisyStorageOT_lemma_4_lam_bd
  have e1 : (1 / 2 ^ n : ℝ) * ∏ i, (1 + q i) = ∏ i, ((1 + q i) / 2) := by
    rw [Finset.prod_div_distrib]; simp; ring
  have e2 : ∏ i, ((1 + q i) / 2) ≤ ∏ i, (q i) ^ Real.logb 2 (4 / 3) := by
    apply Finset.prod_le_prod
    · intro i _; linarith [(hq i).1]
    · intro i _; exact w14_NoisyStorageOT_lemma_4_key _ (hq i).1 (hq i).2
  have e3 : ∏ i, (q i) ^ Real.logb 2 (4 / 3) = (∏ i, q i) ^ Real.logb 2 (4 / 3) :=
    Real.finsetProd_rpow _ _ (fun i _ => by linarith [(hq i).1]) _
  have h0 : 0 ≤ ∏ i, q i := Finset.prod_nonneg (fun i _ => by linarith [(hq i).1])
  have e4 : (∏ i, q i) ^ Real.logb 2 (4 / 3) ≤ (p ^ n) ^ Real.logb 2 (4 / 3) :=
    Real.rpow_le_rpow h0 hprod l0
  have e5 : (p ^ n) ^ Real.logb 2 (4 / 3) = p ^ (Real.logb 2 (4 / 3) * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp, mul_comm]
  rw [e1, ← e5]
  exact e2.trans (e3 ▸ e4)
