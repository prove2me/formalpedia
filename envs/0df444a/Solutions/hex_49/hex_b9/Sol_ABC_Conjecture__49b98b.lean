-- Prove2me | solution 1 for ABC_Conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-11T04:54:47.240627+00:00
-- url     : https://prove2.me/submissions/e98a86e0-bb73-4ff7-a201-734fb13b327a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_88.hex_86.Thm_AbcInequalityRationals_statement_v2

open scoped BigOperators

namespace FiniteAbcOfExplicit

noncomputable def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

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

-- Coprime a b from the pairwise condition and a+b=c
private lemma coprime_ab_of_pairwise {a b c : ℕ} (hb : 0 < b) (hsum : a + b = c)
    (hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime) : Nat.Coprime a b := by
  have hac_lt : a < c := by omega
  have hac : Nat.Coprime a c := hpair (by simp) (by simp) (by omega)
  rw [← hsum] at hac
  rw [Nat.add_comm] at hac
  rwa [Nat.coprime_add_self_right] at hac

-- The squeeze: rad^(1+eps) < c <= K*rad^(1+delta), delta<eps, K>0 ==> rad < K^(1/(eps-delta))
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

-- tower (h+1) x = 2 ^ (tower h x) > 0 regardless of x
private lemma tower_succ_pos (h x : ℕ) : 0 < Common.AbcStatement.tower (h + 1) x := by
  rw [Common.AbcStatement.tower]
  exact Nat.pow_pos (by norm_num : 0 < 2)

theorem finite_abc_of_explicit (eps : ℝ) (heps : 0 < eps) :
    {abc : ℕ × ℕ × ℕ |
        0 < abc.1 ∧ 0 < abc.2.1 ∧ 0 < abc.2.2 ∧
        ({abc.1, abc.2.1, abc.2.2} : Set ℕ).Pairwise Nat.Coprime ∧
        abc.1 + abc.2.1 = abc.2.2 ∧
        (rad (abc.1 * abc.2.1 * abc.2.2) : ℝ) ^ (1 + eps) < abc.2.2}.Finite := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt heps
  let delta : ℝ := 1 / (n + 1 : ℝ)
  have hdelta_pos : 0 < delta := by dsimp [delta]; positivity
  have hde : delta < eps := by simpa [delta] using hn
  let K : ℝ := (Common.AbcStatement.tower 3 (12 * n + 90) : ℕ)
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast tower_succ_pos 2 (12 * n + 90)
  -- the explicit abc hypothesis, specialized to n
  have habc := AbcInequalityRationals.statement_v2 n
  -- habc : NaturalInequalityAt (1/(n+1)) K
  have hgamma : 0 < eps - delta := by linarith
  let B : ℝ := K ^ (1 / (eps - delta))
  have hBpos : 0 < B := by dsimp [B]; exact Real.rpow_pos_of_pos hK _
  let M : ℕ := Nat.ceil (K * B ^ (1 + delta))
  apply (finite_Iic3 M).subset
  intro t ht
  rcases ht with ⟨ha, hb, hc, hpair, hsum, hradlt⟩
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  have hab : Nat.Coprime a b := by
    dsimp [a, b, c]
    exact coprime_ab_of_pairwise hb hsum hpair
  have hc_le : (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + delta) := by
    have h := habc a b c (by simpa [a] using ha) (by simpa [b] using hb)
        (by simpa [a, b] using hab) (by simpa [a, b, c] using hsum)
    -- h : (c:ℝ) ≤ K * (naturalRadical (a*b*c):ℝ)^(1+delta)
    -- do NOT simp [K] (it would unfold tower 3 and blow up heartbeats)
    simpa only [AbcInequalityRationals.AbcStatement.naturalRadical, rad, delta] using h
  have hradpos : 0 < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hrad_lt_B : (rad (a * b * c) : ℝ) < B := by
    dsimp [B]
    apply rad_lt_bound hradpos hK hde
    · simpa [a, b, c] using hradlt
    · exact hc_le
  have hrad_le_B : (rad (a * b * c) : ℝ) ≤ B := le_of_lt hrad_lt_B
  have hpow_le : (rad (a * b * c) : ℝ) ^ (1 + delta) ≤ B ^ (1 + delta) := by
    apply Real.rpow_le_rpow (le_of_lt hradpos) hrad_le_B
    linarith
  have hc_le_M_real : (c : ℝ) ≤ K * B ^ (1 + delta) := le_trans hc_le (by
    exact mul_le_mul_of_nonneg_left hpow_le (le_of_lt hK))
  have hc_le_M : c ≤ M := by
    exact_mod_cast (le_trans hc_le_M_real (Nat.le_ceil (K * B ^ (1 + delta))))
  have ha_le_c : a ≤ c := by dsimp [a, b, c] at *; omega
  have hb_le_c : b ≤ c := by dsimp [a, b, c] at *; omega
  exact ⟨by simpa [a] using le_trans ha_le_c hc_le_M,
         by simpa [b] using le_trans hb_le_c hc_le_M,
         by simpa [c] using hc_le_M⟩

end FiniteAbcOfExplicit

open FiniteAbcOfExplicit

theorem solution (eps : ℝ) (heps : 0 < eps) :
    {abc : ℕ × ℕ × ℕ |
        0 < abc.1 ∧ 0 < abc.2.1 ∧ 0 < abc.2.2 ∧
        ({abc.1, abc.2.1, abc.2.2} : Set ℕ).Pairwise Nat.Coprime ∧
        abc.1 + abc.2.1 = abc.2.2 ∧
        (rad (abc.1 * abc.2.1 * abc.2.2) : ℝ) ^ (1 + eps) < abc.2.2}.Finite := by
  exact finite_abc_of_explicit eps heps
