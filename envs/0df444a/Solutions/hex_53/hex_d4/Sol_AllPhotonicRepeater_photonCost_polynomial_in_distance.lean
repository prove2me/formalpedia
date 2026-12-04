-- Prove2me | solution 1 for AllPhotonicRepeater.photonCost_polynomial_in_distance
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:36:11.410082+00:00
-- url     : https://prove2.me/submissions/5c6512fb-a13f-46f1-9f67-99d1ff961086

import Mathlib
import Definitions.hex_cf.hex_8f.Def_AllPhotonicRepeater_expectedPhotons
import Theorems.hex_aa.hex_75.Thm_AllPhotonicRepeater_exists_tree_zx_success_poly_size
import Theorems.hex_9e.hex_6b.Thm_AllPhotonicRepeater_exists_arms_bell_factor
import Theorems.hex_bf.hex_f6.Thm_AllPhotonicRepeater_repeaterSuccess_ge_and_expectedPhotons_le

open AllPhotonicRepeater

theorem solution (ε0 : ℝ) (h0 : 0 ≤ ε0) (h1 : ε0 < 1 / 2) :
    ∃ C : ℝ, ∃ k : ℕ, ∀ n : ℕ, ∃ m l : ℕ, ∃ b : ℕ → ℕ,
      1 ≤ m ∧ 1 ≤ l ∧ (∀ i ≤ l, 1 ≤ b i) ∧
      0 < repeaterSuccess ε0 n m l b ∧
      expectedPhotons ε0 n m l b ≤ C * ((n : ℝ) + 1) ^ k := by
  obtain ⟨C1, k1, hT⟩ := exists_tree_zx_success_poly_size ε0 h0 h1
  obtain ⟨C2, hA⟩ := exists_arms_bell_factor ε0 h0 (by linarith)
  set D1 := max C1 0
  set D2 := max C2 0
  refine ⟨8 * (2 * D2 * (D1 * (4 * D2) ^ k1 + 1) + 2 * D2), 2 * k1 + 2, fun n => ?_⟩
  obtain ⟨m, hm1, hmC, hB⟩ := hA n
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN1 : 1 ≤ N := by simp [hN]
  have hN0 : 0 < N := by linarith
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmD : (m : ℝ) ≤ D2 * N := hmC.trans (by gcongr; exact le_max_left _ _)
  have hD2 : 0 ≤ D2 := le_max_right _ _
  have hD1 : 0 ≤ D1 := le_max_right _ _
  set δ : ℝ := 1 / (4 * m * N) with hδ
  have hpos : 0 < 4 * (m : ℝ) * N := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one hpos]; nlinarith
  obtain ⟨l, b, hl, hb, hZ, hX, hQ⟩ := hT δ hδ0 hδ1
  have hδn : 2 * (m : ℝ) * n * δ ≤ 1 / 2 := by
    rw [hδ]; field_simp; rw [hN]; nlinarith
  obtain ⟨hP, hE⟩ := repeaterSuccess_ge_and_expectedPhotons_le ε0 h0 (by linarith) n m l b δ
    hm1 hZ hX hδn hB
  refine ⟨m, l, b, hm1, hl, hb, by linarith, hE.trans ?_⟩
  -- bound the tree size
  have hinv : 1 / δ = 4 * m * N := by rw [hδ]; field_simp
  have hQ' : (treeSize l b : ℝ) ≤ D1 * (4 * D2) ^ k1 * N ^ (2 * k1) := by
    refine hQ.trans ?_
    rw [hinv]
    have h4 : 4 * (m : ℝ) * N ≤ 4 * D2 * N ^ 2 := by nlinarith
    calc C1 * (4 * m * N) ^ k1 ≤ D1 * (4 * m * N) ^ k1 := by
          gcongr; exact le_max_left _ _
      _ ≤ D1 * (4 * D2 * N ^ 2) ^ k1 := by gcongr
      _ = D1 * (4 * D2) ^ k1 * N ^ (2 * k1) := by rw [mul_pow, pow_mul]; ring
  have hn : (n : ℝ) ≤ N := by rw [hN]; linarith
  have hpow : N ^ (2 * k1) * N ^ 2 = N ^ (2 * k1 + 2) := by rw [pow_add]
  have hNk : 1 ≤ N ^ (2 * k1) := one_le_pow₀ hN1
  have hNk2 : N ≤ N ^ (2 * k1 + 2) := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ (2 * k1 + 2) := pow_le_pow_right₀ hN1 (by omega)
  have hT0 : (0 : ℝ) ≤ treeSize l b := by positivity
  have hA0 : 0 ≤ D1 * (4 * D2) ^ k1 := by positivity
  have e1 : 2 * (m : ℝ) * n * ((treeSize l b : ℝ) + 1) ≤
      2 * D2 * (D1 * (4 * D2) ^ k1 + 1) * N ^ (2 * k1 + 2) := by
    have : (treeSize l b : ℝ) + 1 ≤ (D1 * (4 * D2) ^ k1 + 1) * N ^ (2 * k1) := by
      nlinarith
    calc 2 * (m : ℝ) * n * ((treeSize l b : ℝ) + 1)
        ≤ 2 * (D2 * N) * N * ((D1 * (4 * D2) ^ k1 + 1) * N ^ (2 * k1)) := by
          gcongr
      _ = 2 * D2 * (D1 * (4 * D2) ^ k1 + 1) * (N ^ (2 * k1) * N ^ 2) := by ring
      _ = _ := by rw [hpow]
  have e2 : 2 * (m : ℝ) ≤ 2 * D2 * N ^ (2 * k1 + 2) := by nlinarith
  nlinarith
