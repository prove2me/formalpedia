-- Prove2me | solution 2 for abc_conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T01:51:46.50632+00:00
-- url     : https://prove2.me/submissions/aae96e7b-8508-4665-9573-51e3f8ad248b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_df.hex_cf.Thm_IutABC_abc_conjecture

open UniqueFactorizationMonoid
open scoped BigOperators

namespace FiniteAbcOfIutB653

noncomputable def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private lemma rad_eq_radical (n : ℕ) : rad n = UniqueFactorizationMonoid.radical n := by
  unfold rad
  exact Nat.radical_eq_prod_primeFactors.symm

private lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  apply Finset.prod_pos
  intro p hp
  exact (Nat.mem_primeFactors.mp (by simpa using hp)).1.pos

private lemma finite_Iic3 (M : ℕ) :
    ({t : ℕ × ℕ × ℕ | t.1 ≤ M ∧ t.2.1 ≤ M ∧ t.2.2 ≤ M} : Set (ℕ × ℕ × ℕ)).Finite := by
  let I : Set ℕ := Set.Iic M
  have hI : I.Finite := Set.finite_Iic M
  have hprod : (I ×ˢ (I ×ˢ I) : Set (ℕ × (ℕ × ℕ))).Finite := hI.prod (hI.prod hI)
  exact hprod.subset (by intro t ht; exact ⟨ht.1, ht.2.1, ht.2.2⟩)

private lemma rad_lt_bound {radV c K eps delta : ℝ} (hrad : 0 < radV) (hK : 0 < K)
    (hde : delta < eps)
    (h1 : radV ^ (1 + eps) < c) (h2 : c ≤ K * radV ^ (1 + delta)) :
    radV < K ^ (1 / (eps - delta)) := by
  have hgamma : 0 < eps - delta := by linarith
  have hradpow : 0 < radV ^ (1 + delta) := Real.rpow_pos_of_pos hrad _
  have hlt : radV ^ (1 + eps) < K * radV ^ (1 + delta) := lt_of_lt_of_le h1 h2
  have hdiv : radV ^ (1 + eps) / radV ^ (1 + delta) < K := by
    rw [div_lt_iff₀ hradpow]
    simpa [mul_comm] using hlt
  have hsub : radV ^ (1 + eps) / radV ^ (1 + delta) = radV ^ (eps - delta) := by
    rw [← Real.rpow_sub hrad]
    congr 1 <;> ring
  rw [hsub] at hdiv
  have hinv : 0 < 1 / (eps - delta) := one_div_pos.mpr hgamma
  have hraised : (radV ^ (eps - delta)) ^ (1 / (eps - delta)) < K ^ (1 / (eps - delta)) :=
    Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hrad) _) hdiv hinv
  have hleft : (radV ^ (eps - delta)) ^ (1 / (eps - delta)) = radV := by
    rw [← Real.rpow_mul (le_of_lt hrad)]
    have : (eps - delta) * (1 / (eps - delta)) = 1 := by field_simp
    rw [this, Real.rpow_one]
  rwa [hleft] at hraised

theorem finite_abc_of_iut (eps : ℝ) (heps : 0 < eps) :
    {abc : ℕ × ℕ × ℕ |
        let a := abc.1; let b := abc.2.1; let c := abc.2.2
        0 < a ∧ 0 < b ∧ 0 < c ∧
        Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c ∧
        a + b = c ∧
        (c : ℝ) > (rad (a * b * c) : ℝ) ^ (1 + eps)}.Finite := by
  classical
  let delta : ℝ := eps / 2
  have hdelta_pos : 0 < delta := by dsimp [delta]; linarith
  have hde : delta < eps := by dsimp [delta]; linarith
  obtain ⟨C, hC⟩ := IutABC.abc_conjecture delta hdelta_pos
  have hCpos : 0 < C := by
    have h := hC 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp [Nat.radical_eq_prod_primeFactors] at h
    norm_num at h
    have hpow : (0 : ℝ) < 2 ^ (1 + delta) := Real.rpow_pos_of_pos (by norm_num) _
    nlinarith
  let B : ℝ := C ^ (1 / (eps - delta))
  have hBpos : 0 < B := by dsimp [B]; exact Real.rpow_pos_of_pos hCpos _
  let M : ℕ := Nat.ceil (C * B ^ (1 + delta))
  apply (finite_Iic3 M).subset
  intro t ht
  dsimp at ht
  rcases ht with ⟨ha, hb, hc, hab, hbc, hac, hsum, hc_gt_rad⟩
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  have hc_le : (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ (1 + delta) := by
    have h := hC a b c (by simpa [a] using ha) (by simpa [b] using hb)
        (by simpa [a, b] using hab) (by simpa [a, b, c] using hsum)
    -- h : (c:ℝ) ≤ C * ((radical (a*b*c):ℕ):ℝ)^(1+delta)
    rw [← rad_eq_radical (a * b * c)] at h
    exact h
  have hradpos : 0 < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hrad_lt_B : (rad (a * b * c) : ℝ) < B := by
    dsimp [B]
    apply rad_lt_bound hradpos hCpos hde
    · simpa [a, b, c] using hc_gt_rad
    · exact hc_le
  have hrad_le_B : (rad (a * b * c) : ℝ) ≤ B := le_of_lt hrad_lt_B
  have hpow_le : (rad (a * b * c) : ℝ) ^ (1 + delta) ≤ B ^ (1 + delta) := by
    apply Real.rpow_le_rpow (le_of_lt hradpos) hrad_le_B
    have : 0 < 1 + delta := by linarith
    exact le_of_lt this
  have hc_le_M_real : (c : ℝ) ≤ C * B ^ (1 + delta) := le_trans hc_le (by
    exact mul_le_mul_of_nonneg_left hpow_le (le_of_lt hCpos))
  have hc_le_M : c ≤ M := by
    exact_mod_cast (le_trans hc_le_M_real (Nat.le_ceil (C * B ^ (1 + delta))))
  have ha_le_c : a ≤ c := by dsimp [a, b, c] at *; omega
  have hb_le_c : b ≤ c := by dsimp [a, b, c] at *; omega
  exact ⟨by simpa [a] using le_trans ha_le_c hc_le_M,
         by simpa [b] using le_trans hb_le_c hc_le_M,
         by simpa [c] using hc_le_M⟩

end FiniteAbcOfIutB653

open FiniteAbcOfIutB653

theorem solution (eps : ℝ) (heps : 0 < eps) :
    {abc : ℕ × ℕ × ℕ |
        let a := abc.1; let b := abc.2.1; let c := abc.2.2
        0 < a ∧ 0 < b ∧ 0 < c ∧
        Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c ∧
        a + b = c ∧
        (c : ℝ) > (rad (a * b * c) : ℝ) ^ (1 + eps)}.Finite := by
  exact finite_abc_of_iut eps heps
