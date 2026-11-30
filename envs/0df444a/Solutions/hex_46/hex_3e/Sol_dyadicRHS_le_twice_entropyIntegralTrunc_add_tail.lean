-- Prove2me | solution 1 for dyadicRHS_le_twice_entropyIntegralTrunc_add_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:09:32.384982+00:00
-- url     : https://prove2.me/submissions/3f29e553-8396-44e0-86a1-cb8284d0d2e7

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_33.hex_bf.Thm_sqrtEntropy_nonneg
import Theorems.hex_6a.hex_d9.Thm_sqrtEntropy_anti_eps_of_totallyBounded
import Theorems.hex_56.hex_77.Thm_dudleyIntegrand_anti_eps_of_totallyBounded
import Theorems.hex_d6.hex_f1.Thm_entropyIntegralENNRealTrunc_lt_top

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D)
    {K : ℕ} (hK : 1 ≤ K) :
    let δ := D * (2 : ℝ)^(-(K : ℤ))
    dyadicRHS_real s D K ≤ 2 * entropyIntegralTrunc s δ D + 2 * δ * sqrtEntropy δ s := by
  intro δ
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_D : δ ≤ D := by
    simp only [δ]
    have h1 : (2 : ℝ) ^ (-(K : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by simp)
    calc D * (2 : ℝ) ^ (-(K : ℤ)) ≤ D * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hD)
      _ = D := mul_one D
  have h_trunc_nonneg : 0 ≤ entropyIntegralTrunc s δ D := ENNReal.toReal_nonneg
  have h_sqrtE_nonneg : 0 ≤ sqrtEntropy δ s := sqrtEntropy_nonneg _ _

  -- Case K = 1: dyadicRHS = 2δf(δ), and 2*entropyIntegralTrunc ≥ 0
  -- So dyadicRHS = 2δf(δ) ≤ 2*entropyIntegralTrunc + 2δf(δ) ✓
  by_cases hK1 : K = 1
  · subst hK1
    unfold dyadicRHS_real
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      neg_add_rev]
    -- Normalize the exponent expressions
    have h_exp_eq1 : (2 : ℝ) ^ ((-1 : ℤ) + (-0 : ℤ)) = 2⁻¹ := by norm_num
    have h_exp_eq2 : (2 : ℝ) ^ (-(1 : ℕ) : ℤ) = 2⁻¹ := by norm_num
    simp only [h_exp_eq1, h_exp_eq2]
    -- dyadicRHS_real s D 1 = D * 2⁻¹ * sqrtE(D/2) + D * 2⁻¹ * sqrtE(D/2) = 2 * (D/2) * sqrtE(D/2)
    have h_eq : D * (2⁻¹ * sqrtEntropy (D * 2⁻¹) s) + D * 2⁻¹ * sqrtEntropy (D * 2⁻¹) s =
        2 * (D * 2⁻¹) * sqrtEntropy (D * 2⁻¹) s := by ring
    rw [h_eq]
    -- Need: 2 * δ * sqrtE(δ) ≤ 2 * entropyIntegralTrunc + 2 * δ * sqrtE(δ)
    -- Note: δ = D * 2⁻¹ since 2 ^ (-↑1) = 2⁻¹
    have h_delta_eq : δ = D * 2⁻¹ := by
      simp only [δ, h_exp_eq2]
    rw [h_delta_eq]
    rw [h_delta_eq] at h_trunc_nonneg
    linarith

  · -- Case K ≥ 2: Use the Riemann sum bound for antitone functions
    have hK_ge_2 : 2 ≤ K := by omega

    have h_trunc_finite : entropyIntegralENNRealTrunc s δ D < ⊤ :=
      entropyIntegralENNRealTrunc_lt_top hδ_pos hs

    -- ε(j) = D * 2^{-j}
    let ε := fun j : ℕ => D * (2 : ℝ)^(-(j : ℤ))

    -- Basic facts about ε
    have hε_pos : ∀ j : ℕ, 0 < ε j := fun j => by positivity
    have hε_K_eq_δ : ε K = δ := rfl

    -- Key algebraic identity: D * 2^{-(k+1)} = ε(k+1)
    have h_term_eq : ∀ k : ℕ,
        D * (2 : ℝ)^(-((k : ℤ) + 1)) * sqrtEntropy (D * (2 : ℝ)^(-((k : ℤ) + 1))) s
        = ε (k + 1) * sqrtEntropy (ε (k + 1)) s := by
      intro k
      simp only [ε]
      congr 2

    -- Rewrite the sum using ε notation
    have h_sum_eq : D * ∑ k ∈ Finset.range K,
        (2 : ℝ)^(-((k : ℤ) + 1)) * sqrtEntropy (D * (2 : ℝ)^(-((k : ℤ) + 1))) s
        = ∑ k ∈ Finset.range K, ε (k + 1) * sqrtEntropy (ε (k + 1)) s := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      -- D * (2^{-(k+1)} * sqrtE(D*2^{-(k+1)})) = D*2^{-(k+1)} * sqrtE(D*2^{-(k+1)})
      -- = ε(k+1) * sqrtE(ε(k+1))
      have : D * ((2 : ℝ)^(-((k : ℤ) + 1)) * sqrtEntropy (D * (2 : ℝ)^(-((k : ℤ) + 1))) s) =
          D * (2 : ℝ)^(-((k : ℤ) + 1)) * sqrtEntropy (D * (2 : ℝ)^(-((k : ℤ) + 1))) s := by ring
      rw [this]
      exact h_term_eq k

    -- dyadicRHS_real = Σ_{k<K} ε(k+1) * f(ε(k+1)) + δ * f(δ)
    have h_dyadic_decomp : dyadicRHS_real s D K =
        ∑ k ∈ Finset.range K, ε (k + 1) * sqrtEntropy (ε (k + 1)) s + δ * sqrtEntropy δ s := by
      unfold dyadicRHS_real
      rw [h_sum_eq]

    -- The sum Σ_{k<K} ε(k+1) f(ε(k+1)) = Σ_{j∈{1,...,K}} ε(j) f(ε(j))
    -- Split off the last term (j = K):
    -- = Σ_{j∈{1,...,K-1}} ε(j) f(ε(j)) + ε(K) f(ε(K))
    have h_range_succ : Finset.range K = Finset.range (K - 1) ∪ {K - 1} := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton]
      omega

    have h_disjoint : Disjoint (Finset.range (K - 1)) {K - 1} := by
      simp [Finset.disjoint_singleton_right, Finset.mem_range]

    have h_sum_split : ∑ k ∈ Finset.range K, ε (k + 1) * sqrtEntropy (ε (k + 1)) s =
        ∑ k ∈ Finset.range (K - 1), ε (k + 1) * sqrtEntropy (ε (k + 1)) s +
        ε K * sqrtEntropy (ε K) s := by
      rw [h_range_succ, Finset.sum_union h_disjoint]
      simp only [Finset.sum_singleton]
      congr 1
      have : K - 1 + 1 = K := by omega
      rw [this]

    -- Now: dyadicRHS_real = (main sum) + ε(K)*f(ε(K)) + δ*f(δ) = (main sum) + 2δ*f(δ)
    have h_dyadic_eq_main_plus_tail : dyadicRHS_real s D K =
        ∑ k ∈ Finset.range (K - 1), ε (k + 1) * sqrtEntropy (ε (k + 1)) s +
        2 * δ * sqrtEntropy δ s := by
      rw [h_dyadic_decomp, h_sum_split, ← hε_K_eq_δ]
      ring

    -- For totally bounded sets, sqrtEntropy is antitone
    have h_anti : ∀ a b : ℝ, 0 < a → a ≤ b → sqrtEntropy b s ≤ sqrtEntropy a s := by
      intro a b ha hab
      exact sqrtEntropy_anti_eps_of_totallyBounded ha hab hs

    -- Each ε(j+1) = ε(j) / 2, so the interval [ε(j+1), ε(j)] has width ε(j)/2
    have hε_half : ∀ j : ℕ, ε (j + 1) = ε j / 2 := by
      intro j
      simp only [ε]
      rw [show (-(j + 1 : ℕ) : ℤ) = -↑j - 1 by push_cast; ring]
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring

    -- Key lemma for each term: ε(j) * f(ε(j)) ≤ 2 * ∫_{Ioc(ε(j+1), ε(j))} (dudleyIntegrand · s)
    have h_term_bound : ∀ j : ℕ, 1 ≤ j →
        ε j * sqrtEntropy (ε j) s ≤
        2 * (∫⁻ t in Set.Ioc (ε (j + 1)) (ε j), dudleyIntegrand t s).toReal := by
      intro j hj
      have hεj_pos : 0 < ε j := hε_pos j
      have hεj1_pos : 0 < ε (j + 1) := hε_pos (j + 1)
      have hεj1_lt_εj : ε (j + 1) < ε j := by
        rw [hε_half j]
        linarith
      have h_width : ε j - ε (j + 1) = ε j / 2 := by
        rw [hε_half j]
        ring
      -- sqrtEntropy is antitone on [ε(j+1), ε(j)]
      have h_anti_interval : ∀ t ∈ Set.Ioc (ε (j + 1)) (ε j),
          sqrtEntropy (ε j) s ≤ sqrtEntropy t s := by
        intro t ht
        exact h_anti t (ε j) (lt_of_le_of_lt (le_of_lt hεj1_pos) ht.1) ht.2
      -- The integral is at least (width) * f(ε(j))
      have h_const_integral : (ε j - ε (j + 1)) * sqrtEntropy (ε j) s =
          (∫⁻ _ in Set.Ioc (ε (j + 1)) (ε j),
            ENNReal.ofReal (sqrtEntropy (ε j) s)).toReal := by
        rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc]
        rw [ENNReal.toReal_mul]
        rw [ENNReal.toReal_ofReal (le_of_lt (by linarith : 0 < ε j - ε (j + 1)))]
        rw [ENNReal.toReal_ofReal (sqrtEntropy_nonneg _ _)]
        ring
      -- The constant integral ≤ the function integral (antitone bound)
      have h_const_le : (∫⁻ _ in Set.Ioc (ε (j + 1)) (ε j), ENNReal.ofReal (sqrtEntropy (ε j) s)) ≤
          (∫⁻ t in Set.Ioc (ε (j + 1)) (ε j), dudleyIntegrand t s) := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro t ht
        unfold dudleyIntegrand
        exact ENNReal.ofReal_le_ofReal (h_anti_interval t ht)
      -- Combine
      calc ε j * sqrtEntropy (ε j) s
          = 2 * ((ε j - ε (j + 1)) * sqrtEntropy (ε j) s) := by rw [h_width]; ring
        _ = 2 * (∫⁻ _ in Set.Ioc (ε (j + 1)) (ε j),
              ENNReal.ofReal (sqrtEntropy (ε j) s)).toReal := by rw [h_const_integral]
        _ ≤ 2 * (∫⁻ t in Set.Ioc (ε (j + 1)) (ε j), dudleyIntegrand t s).toReal := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
            apply ENNReal.toReal_mono _ h_const_le
            -- Finiteness: the integral over a finite interval with bounded integrand is finite
            apply ne_top_of_lt
            calc ∫⁻ t in Set.Ioc (ε (j + 1)) (ε j), dudleyIntegrand t s
                ≤ ∫⁻ t in Set.Ioc (ε (j + 1)) (ε j), dudleyIntegrand (ε (j + 1)) s := by
                  apply setLIntegral_mono' measurableSet_Ioc
                  intro t ht
                  apply dudleyIntegrand_anti_eps_of_totallyBounded hεj1_pos (le_of_lt ht.1) hs
              _ = ENNReal.ofReal (ε j - ε (j + 1)) * dudleyIntegrand (ε (j + 1)) s := by
                  rw [setLIntegral_const, Real.volume_Ioc, mul_comm]
              _ < ⊤ := by
                  apply ENNReal.mul_lt_top
                  · exact ENNReal.ofReal_lt_top
                  · unfold dudleyIntegrand; exact ENNReal.ofReal_lt_top

    have h_main_sum_bound : ∑ k ∈ Finset.range (K - 1), ε (k + 1) * sqrtEntropy (ε (k + 1)) s ≤
        2 * entropyIntegralTrunc s δ D := by
      -- Sum the term bounds
      have h_sum_term_bounds : ∑ k ∈ Finset.range (K - 1), ε (k + 1) * sqrtEntropy (ε (k + 1)) s ≤
          ∑ k ∈ Finset.range (K - 1),
            2 * (∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand t s).toReal := by
        apply Finset.sum_le_sum
        intro k hk
        -- k ∈ range (K-1) means k < K-1, so k+1 ≤ K-1, so 1 ≤ k+1
        have h1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
        exact h_term_bound (k + 1) h1

      -- Pull out the factor of 2
      have h_factor_2 : ∑ k ∈ Finset.range (K - 1),
          2 * (∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand t s).toReal =
          2 * ∑ k ∈ Finset.range (K - 1),
            (∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand t s).toReal := by
        rw [Finset.mul_sum]

      have h_union_bound : ∑ k ∈ Finset.range (K - 1),
          (∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand t s).toReal ≤
          entropyIntegralTrunc s δ D := by

        -- First show the ENNReal sum is finite
        have h_each_finite : ∀ k ∈ Finset.range (K - 1),
            (∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand t s) < ⊤ := by
          intro k _
          have hεk2_pos : 0 < ε (k + 2) := hε_pos (k + 2)
          calc ∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand t s
              ≤ ∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand (ε (k + 2)) s := by
                apply setLIntegral_mono' measurableSet_Ioc
                intro t ht
                apply dudleyIntegrand_anti_eps_of_totallyBounded hεk2_pos (le_of_lt ht.1) hs
            _ = ENNReal.ofReal (ε (k + 1) - ε (k + 2)) * dudleyIntegrand (ε (k + 2)) s := by
                rw [setLIntegral_const, Real.volume_Ioc, mul_comm]
            _ < ⊤ := by
                apply ENNReal.mul_lt_top
                · exact ENNReal.ofReal_lt_top
                · unfold dudleyIntegrand; exact ENNReal.ofReal_lt_top

        -- Each interval Ioc(ε(k+2), ε(k+1)) ⊆ Ioc(δ, D)
        have h_interval_subset : ∀ k ∈ Finset.range (K - 1),
            Set.Ioc (ε (k + 2)) (ε (k + 1)) ⊆ Set.Ioc δ D := by
          intro k hk
          have hk_lt : k < K - 1 := Finset.mem_range.mp hk
          intro t ht
          constructor
          · -- δ = ε(K) ≤ ε(k+2) < t
            calc δ = ε K := rfl
              _ ≤ ε (k + 2) := by
                simp only [ε]
                apply mul_le_mul_of_nonneg_left _ (le_of_lt hD)
                apply zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2 : ℝ))
                simp only [neg_le_neg_iff, Int.ofNat_le]
                omega
              _ < t := ht.1
          · -- t ≤ ε(k+1) ≤ ε(1) = D/2 ≤ D
            calc t ≤ ε (k + 1) := ht.2
              _ ≤ ε 1 := by
                simp only [ε]
                apply mul_le_mul_of_nonneg_left _ (le_of_lt hD)
                apply zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2 : ℝ))
                simp only [neg_le_neg_iff, Int.ofNat_le]
                omega
              _ = D / 2 := by simp only [ε]; ring
              _ ≤ D := by linarith

        -- First, prove intervals are pairwise disjoint
        have h_disjoint_intervals : Set.PairwiseDisjoint (Finset.range (K - 1))
            (fun k => Set.Ioc (ε (k + 2)) (ε (k + 1))) := by
          intro i hi j hj hij
          simp only [Set.disjoint_iff]
          intro x hx
          simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_empty_iff_false] at hx ⊢
          obtain ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩ := hx
          by_cases h : i < j
          · have : i + 2 ≤ j + 1 := by omega
            have hε_le : ε (j + 1) ≤ ε (i + 2) := by
              simp only [ε]
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hD)
              apply zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2 : ℝ))
              simp only [neg_le_neg_iff, Int.ofNat_le]
              exact this
            linarith
          · have hji : j < i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hij)
            have : j + 2 ≤ i + 1 := by omega
            have hε_le : ε (i + 1) ≤ ε (j + 2) := by
              simp only [ε]
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hD)
              apply zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2 : ℝ))
              simp only [neg_le_neg_iff, Int.ofNat_le]
              exact this
            linarith

        -- Union of intervals is contained in Ioc δ D
        have h_union_subset : ⋃ k ∈ Finset.range (K - 1),
            Set.Ioc (ε (k + 2)) (ε (k + 1)) ⊆ Set.Ioc δ D := by
          intro x hx
          simp only [Set.mem_iUnion, Finset.mem_range] at hx
          obtain ⟨k, hk, hxk⟩ := hx
          exact h_interval_subset k (Finset.mem_range.mpr hk) hxk

        -- The ENNReal sum of the integrals via disjoint union
        have h_ennreal_sum : ∑ k ∈ Finset.range (K - 1),
            (∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand t s) ≤
            entropyIntegralENNRealTrunc s δ D := by
          -- Sum = integral over disjoint union ≤ integral over Ioc δ D
          calc ∑ k ∈ Finset.range (K - 1),
              (∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand t s)
              = ∫⁻ t in ⋃ k ∈ Finset.range (K - 1), Set.Ioc (ε (k + 2)) (ε (k + 1)),
                  dudleyIntegrand t s := by
                symm
                apply MeasureTheory.lintegral_biUnion_finset
                · exact h_disjoint_intervals
                · intro k _; exact measurableSet_Ioc
            _ ≤ ∫⁻ t in Set.Ioc δ D, dudleyIntegrand t s := by
                apply MeasureTheory.lintegral_mono'
                · exact Measure.restrict_mono h_union_subset le_rfl
                · exact fun _ => le_rfl
            _ = entropyIntegralENNRealTrunc s δ D := rfl

        -- Now convert to real: ∑ (f k).toReal = (∑ f k).toReal ≤ entropyIntegralTrunc
        have h_sum_finite : ∑ k ∈ Finset.range (K - 1),
            (∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand t s) < ⊤ :=
          lt_of_le_of_lt h_ennreal_sum h_trunc_finite
        -- Convert sum of toReal to toReal of sum
        have h_toReal_sum : ∑ k ∈ Finset.range (K - 1),
            (∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand t s).toReal =
            (∑ k ∈ Finset.range (K - 1),
              ∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand t s).toReal := by
          symm
          apply ENNReal.toReal_sum
          intro k hk
          exact ne_top_of_lt (h_each_finite k hk)
        rw [h_toReal_sum]
        unfold entropyIntegralTrunc
        exact (ENNReal.toReal_le_toReal (ne_top_of_lt h_sum_finite)
          (ne_top_of_lt h_trunc_finite)).mpr h_ennreal_sum

      calc ∑ k ∈ Finset.range (K - 1), ε (k + 1) * sqrtEntropy (ε (k + 1)) s
          ≤ ∑ k ∈ Finset.range (K - 1),
              2 * (∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand t s).toReal :=
            h_sum_term_bounds
        _ = 2 * ∑ k ∈ Finset.range (K - 1),
              (∫⁻ t in Set.Ioc (ε (k + 2)) (ε (k + 1)), dudleyIntegrand t s).toReal :=
            h_factor_2
        _ ≤ 2 * entropyIntegralTrunc s δ D :=
            mul_le_mul_of_nonneg_left h_union_bound (by norm_num : (0 : ℝ) ≤ 2)

    -- Final step: combine the decomposition with the main sum bound
    calc dyadicRHS_real s D K
        = ∑ k ∈ Finset.range (K - 1), ε (k + 1) * sqrtEntropy (ε (k + 1)) s +
          2 * δ * sqrtEntropy δ s := h_dyadic_eq_main_plus_tail
      _ ≤ 2 * entropyIntegralTrunc s δ D + 2 * δ * sqrtEntropy δ s := by
          linarith [h_main_sum_bound]
