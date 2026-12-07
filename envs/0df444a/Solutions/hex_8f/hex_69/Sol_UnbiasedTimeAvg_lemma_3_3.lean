-- Prove2me | solution 1 for UnbiasedTimeAvg.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T18:08:19.028091+00:00
-- url     : https://prove2.me/submissions/c7f97d80-1da6-4a40-aaac-84bd26350888

import Mathlib
import Definitions.hex_b4.hex_22.Def_UnbiasedTimeAvg_ChainModel
import Definitions.hex_54.hex_07.Def_UnbiasedTimeAvg_AssumptionA1
import Definitions.hex_9c.hex_ea.Def_UnbiasedTimeAvg_nuBar
import Definitions.hex_7e.hex_54.Def_UnbiasedTimeAvg_levelEstimator
import Definitions.hex_e0.hex_b8.Def_UnbiasedTimeAvg_singleTermEstimator
import Definitions.hex_d1.hex_f2.Def_UnbiasedTimeAvg_levelProb
import Definitions.hex_e1.hex_2d.Def_UnbiasedTimeAvg_costZ
import Theorems.hex_09.hex_59.Thm_UnbiasedTimeAvg_lemma_3_2
import Theorems.hex_68.hex_41.Thm_UnbiasedTimeAvg_eq_3_8

open MeasureTheory ProbabilityTheory Filter Topology UnbiasedTimeAvg
open scoped ENNReal

private lemma nuBar_pos_33 {ν : ℕ → ℝ} (hν : A1Sequence ν) (j : ℕ) : 0 < nuBar ν j := by
  unfold nuBar
  have hsum : Summable (fun i : ℕ => Real.sqrt (ν (i + j) / (((i + j : ℕ) : ℝ) + 1))) :=
    (summable_nat_add_iff j).mpr hν.summable_sqrt
  exact hsum.tsum_pos (fun i => Real.sqrt_nonneg _) 0
    (Real.sqrt_pos.mpr (div_pos (hν.pos _) (by positivity)))

private lemma nuBar_anti_33 {ν : ℕ → ℝ} (hν : A1Sequence ν) {m n : ℕ} (hmn : m ≤ n) :
    nuBar ν n ≤ nuBar ν m := by
  unfold nuBar
  have hsum : Summable (fun i : ℕ => Real.sqrt (ν (i + m) / (((i + m : ℕ) : ℝ) + 1))) :=
    (summable_nat_add_iff m).mpr hν.summable_sqrt
  have hsplit := hsum.sum_add_tsum_nat_add (n - m)
  have htail : (∑' i : ℕ, Real.sqrt (ν (i + (n - m) + m) / (((i + (n - m) + m : ℕ) : ℝ) + 1))) =
      ∑' i : ℕ, Real.sqrt (ν (i + n) / (((i + n : ℕ) : ℝ) + 1)) := by
    congr 1
    ext i
    have hi : i + (n - m) + m = i + n := by omega
    rw [hi]
  have hfin : 0 ≤ ∑ i ∈ Finset.range (n - m),
      Real.sqrt (ν (i + m) / (((i + m : ℕ) : ℝ) + 1)) :=
    Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  linarith

theorem solution
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) {ν : ℕ → ℝ} (hA1 : AssumptionA1 P U g f x₀ ν)
    (b' k : ℕ) (hk : 1 ≤ k) (hb' : 2 * b' ≤ k)
    (N : Ω → ℕ) (hN : Measurable N) (hN_indep : IndepFun N (fun ω i => U i ω) P)
    (hN_law : ∀ l, P {ω | N ω = l} = ENNReal.ofReal (levelProb ν k l))
    (μ : ℝ) (hμ : Tendsto (fun h : ℕ => ∫ ω, f (coupledChain g x₀ U h 0 ω) ∂P) atTop (𝓝 μ)) :
    MemLp (singleTermEstimator g x₀ U f b' k (levelProb ν k) N) 2 P ∧
    ∫ ω, (levelEstimator g x₀ U f b' k 0 ω +
      singleTermEstimator g x₀ U f b' k (levelProb ν k) N ω) ∂P = μ ∧
    Summable (fun l : ℕ => levelProb ν k l * (3 * (k : ℝ) * 2 ^ l)) ∧
    costZ (levelProb ν k) k ≤ 9 * k ∧
    (k : ℝ) * ∫ ω, (singleTermEstimator g x₀ U f b' k (levelProb ν k) N ω) ^ 2 ∂P
      ≤ 20 * (nuBar ν (b' / 2)) ^ 2 := by
  obtain ⟨hp_pos, hsum_diff, hsum_2p, _, hp1_ge, hp0_ge, hsum_p⟩ := eq_3_8 hA1.seq k hk
  have h32 := lemma_3_2 hM hA1 b' k hk hb' (levelProb ν k) hp_pos N hN hN_indep hN_law μ hμ
  dsimp only at h32
  set M : ℝ≥0∞ := ENNReal.ofReal (2 * (nuBar ν (b' / 2)) ^ 2 * (1 / levelProb ν k 0 + 1 / levelProb ν k 1)) +
    ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((1 : ℤ) - (j : ℤ)) *
      (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) ^ 2 / levelProb ν k (j + 2)) with hM_def
  obtain ⟨hcost_le, hZ_enn, hZ_fin⟩ := h32
  have hnuBar_k_pos : 0 < nuBar ν k := nuBar_pos_33 hA1.seq k
  have hnuBar_b_pos : 0 < nuBar ν (b' / 2) := nuBar_pos_33 hA1.seq (b' / 2)
  have hnuBar_le : nuBar ν k ≤ nuBar ν (b' / 2) := nuBar_anti_33 hA1.seq (by omega)
  -- Simplify each term in the tail series of M
  have hterm_eq : ∀ j : ℕ,
      (2 : ℝ) ^ ((1 : ℤ) - (j : ℤ)) *
        (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) ^ 2 / levelProb ν k (j + 2) =
      8 * (nuBar ν k) ^ 2 *
        ((nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) / nuBar ν k) := by
    intro j
    have hpj : levelProb ν k (j + 2) =
        (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) / ((2 : ℝ) ^ (j + 2) * nuBar ν k) := rfl
    have hdiff_pos : 0 < nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1)) := by
      have hp_pos_j := hp_pos (j + 2)
      rw [hpj] at hp_pos_j
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 2) * nuBar ν k := by positivity
      exact (div_pos_iff_of_pos_right hden_pos).mp hp_pos_j
    rw [hpj]
    have hpow : (2 : ℝ) ^ ((1 : ℤ) - (j : ℤ)) * (2 : ℝ) ^ (j + 2) = 8 := by
      rw [← zpow_natCast (2 : ℝ) (j + 2), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : ((1 : ℤ) - (j : ℤ)) + ((j + 2 : ℕ) : ℤ) = 3 := by omega
      rw [hexp]
      norm_num
    have hne1 : nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1)) ≠ 0 := hdiff_pos.ne'
    have hne2 : nuBar ν k ≠ 0 := hnuBar_k_pos.ne'
    calc (2 : ℝ) ^ ((1 : ℤ) - (j : ℤ)) *
          (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) ^ 2 /
          ((nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) / ((2 : ℝ) ^ (j + 2) * nuBar ν k))
        = ((2 : ℝ) ^ ((1 : ℤ) - (j : ℤ)) * (2 : ℝ) ^ (j + 2)) * nuBar ν k *
          (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) := by
            field_simp [hne1, hne2]
      _ = 8 * nuBar ν k * (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) := by rw [hpow]
      _ = 8 * (nuBar ν k) ^ 2 *
          ((nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) / nuBar ν k) := by
            field_simp [hne2]
  have htail_hasSum : HasSum (fun j : ℕ =>
      (2 : ℝ) ^ ((1 : ℤ) - (j : ℤ)) *
        (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) ^ 2 / levelProb ν k (j + 2))
      (8 * (nuBar ν k) ^ 2) := by
    have h := hsum_diff.mul_left (8 * (nuBar ν k) ^ 2)
    rw [mul_one] at h
    exact h.congr_fun (fun j => hterm_eq j)
  have htail_enn : (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((1 : ℤ) - (j : ℤ)) *
      (nuBar ν (k * 2 ^ j) - nuBar ν (k * 2 ^ (j + 1))) ^ 2 / levelProb ν k (j + 2))) =
      ENNReal.ofReal (8 * (nuBar ν k) ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => div_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (hp_pos _).le) htail_hasSum.summable, htail_hasSum.tsum_eq]
  -- Bound the first term of M
  have hinv_sum : 1 / levelProb ν k 0 + 1 / levelProb ν k 1 ≤ 6 := by
    have h0 : 1 / levelProb ν k 0 ≤ 2 := by
      rw [div_le_iff₀ (hp_pos 0)]; linarith
    have h1 : 1 / levelProb ν k 1 ≤ 4 := by
      rw [div_le_iff₀ (hp_pos 1)]; linarith
    linarith
  have hM_le : M ≤ ENNReal.ofReal (20 * (nuBar ν (b' / 2)) ^ 2) := by
    rw [hM_def, htail_enn, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq_le : (nuBar ν k) ^ 2 ≤ (nuBar ν (b' / 2)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (nuBar ν (b' / 2))]
  have hM_ne_top : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM_le
  obtain ⟨hZ_memLp, hunbiased⟩ := hZ_fin hM_ne_top
  -- Second moment bound in ℝ
  have hZ_sq_real : (k : ℝ) * ∫ ω, (singleTermEstimator g x₀ U f b' k (levelProb ν k) N ω) ^ 2 ∂P
      ≤ 20 * (nuBar ν (b' / 2)) ^ 2 := by
    have hlint : ∫⁻ ω, ENNReal.ofReal ((singleTermEstimator g x₀ U f b' k (levelProb ν k) N ω) ^ 2) ∂P =
        ENNReal.ofReal (∫ ω, (singleTermEstimator g x₀ U f b' k (levelProb ν k) N ω) ^ 2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hZ_memLp.integrable_sq
        (Filter.Eventually.of_forall (fun ω => sq_nonneg _))).symm
    have hcomb : (k : ℝ≥0∞) * ENNReal.ofReal (∫ ω, (singleTermEstimator g x₀ U f b' k (levelProb ν k) N ω) ^ 2 ∂P)
        ≤ ENNReal.ofReal (20 * (nuBar ν (b' / 2)) ^ 2) := by
      rw [← hlint]
      exact le_trans hZ_enn hM_le
    rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)] at hcomb
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg k) (integral_nonneg (fun _ => sq_nonneg _))),
      ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto
  -- Summability and bound on costZ
  have h2p_summable : Summable (fun l : ℕ => (2 : ℝ) ^ l * levelProb ν k l) :=
    (summable_nat_add_iff 2).mp hsum_2p.summable
  have hcost_summable : Summable (fun l : ℕ => levelProb ν k l * (3 * (k : ℝ) * 2 ^ l)) :=
    (h2p_summable.mul_left (3 * (k : ℝ))).congr (fun l => by ring)
  have hsum_2p_le : ∑' l : ℕ, (2 : ℝ) ^ l * levelProb ν k l ≤ 3 := by
    have hsplit := h2p_summable.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
    rw [hsum_2p.tsum_eq] at hsplit
    have hp01_le : levelProb ν k 0 + levelProb ν k 1 ≤ 1 := by
      have hpsplit := hsum_p.summable.sum_add_tsum_nat_add 2
      rw [Finset.sum_range_succ, Finset.sum_range_one, hsum_p.tsum_eq] at hpsplit
      have htail_nn : 0 ≤ ∑' j : ℕ, levelProb ν k (j + 2) := tsum_nonneg (fun j => (hp_pos _).le)
      linarith
    have hp0_nn : 0 ≤ levelProb ν k 0 := (hp_pos 0).le
    norm_num at hsplit
    linarith
  have hcost_9k : costZ (levelProb ν k) k ≤ 9 * (k : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ 3 * (k : ℝ) := by positivity
    calc costZ (levelProb ν k) k
        ≤ 3 * (k : ℝ) * ∑' l : ℕ, (2 : ℝ) ^ l * levelProb ν k l := hcost_le
      _ ≤ 3 * (k : ℝ) * 3 := mul_le_mul_of_nonneg_left hsum_2p_le hk_nn
      _ = 9 * (k : ℝ) := by ring
  exact ⟨hZ_memLp, hunbiased, hcost_summable, hcost_9k, hZ_sq_real⟩
