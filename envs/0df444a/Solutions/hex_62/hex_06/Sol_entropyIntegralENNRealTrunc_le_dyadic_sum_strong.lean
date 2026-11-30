-- Prove2me | solution 1 for entropyIntegralENNRealTrunc_le_dyadic_sum_strong
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:50.922322+00:00
-- url     : https://prove2.me/submissions/bb724961-a607-48aa-be81-4037b167ac79

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_56.hex_77.Thm_dudleyIntegrand_anti_eps_of_totallyBounded
import Theorems.hex_f1.hex_9a.Thm_setLIntegral_Ioc_le_length_mul_sup
import Theorems.hex_62.hex_c4.Thm_entropyIntegralENNRealTrunc_split
import Theorems.hex_91.hex_fd.Thm_dyadicRHS_ENNReal_half_step

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution
    (s : Set A) (hs : TotallyBounded s) :
    ∀ (K : ℕ), 1 ≤ K →
      ∀ (D : ℝ), 0 < D →
        let δ := D * (2 : ℝ)^(-(K : ℤ))
        entropyIntegralENNRealTrunc s δ D ≤ dyadicRHS_ENNReal s D K := by
  intro K hK
  -- We use strong induction on K starting from K = 1
  induction K with
  | zero => omega
  | succ n IH =>
    cases n with
    | zero =>
      -- Base case: K = 1
      intro D hD
      simp only [Nat.zero_add, Nat.cast_one, zpow_neg_one]
      -- δ = D / 2
      have hδ_eq : D * (2 : ℝ)⁻¹ = D / 2 := by ring
      -- The integrand on (D/2, D] is bounded by f(D/2) (antitonicity)
      have hδ_pos : 0 < D / 2 := by linarith
      have hδ_le_D : D / 2 ≤ D := by linarith
      unfold entropyIntegralENNRealTrunc
      have hbound : ∀ x ∈ Set.Ioc (D / 2) D, dudleyIntegrand x s ≤ dudleyIntegrand (D / 2) s := by
        intro x hx
        exact dudleyIntegrand_anti_eps_of_totallyBounded hδ_pos (le_of_lt hx.1) hs
      calc ∫⁻ eps in Set.Ioc (D * (2 : ℝ)⁻¹) D, dudleyIntegrand eps s
          = ∫⁻ eps in Set.Ioc (D / 2) D, dudleyIntegrand eps s := by rw [hδ_eq]
        _ ≤ ENNReal.ofReal (D - D / 2) * dudleyIntegrand (D / 2) s :=
            setLIntegral_Ioc_le_length_mul_sup hbound
        _ = ENNReal.ofReal (D / 2) * dudleyIntegrand (D / 2) s := by
            congr 1
            · congr 1; ring
        _ ≤ ENNReal.ofReal D * (ENNReal.ofReal ((2 : ℝ)⁻¹) * dudleyIntegrand (D / 2) s) +
              ENNReal.ofReal (D / 2) * dudleyIntegrand (D / 2) s := by
            -- The sum part: D * 2^{-1} * f(D/2) = D/2 * f(D/2)
            -- So LHS ≤ D/2 * f(D/2) + D/2 * f(D/2)
            have h1 : ENNReal.ofReal D * (ENNReal.ofReal ((2 : ℝ)⁻¹) * dudleyIntegrand (D / 2) s)
                = ENNReal.ofReal (D / 2) * dudleyIntegrand (D / 2) s := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hD)]
              simp only [mul_comm D 2⁻¹, inv_mul_eq_div]
            rw [h1]
            exact le_add_self
        _ = dyadicRHS_ENNReal s D 1 := by
            -- Unfold dyadicRHS_ENNReal for K = 1
            unfold dyadicRHS_ENNReal
            simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
              zpow_neg_one, Nat.cast_one]
            ring_nf
    | succ n' =>
      -- Inductive step: K' = n' + 1
      intro D hD
      let K' := n' + 1
      have hK'_ge_1 : 1 ≤ K' := Nat.one_le_of_lt (Nat.lt_add_of_pos_right Nat.zero_lt_one)
      have hK_eq : n' + 2 = K' + 1 := rfl
      have hδ_eq : D * (2 : ℝ) ^ (-((n' + 2 : ℕ) : ℤ)) =
          (D / 2) * (2 : ℝ) ^ (-(K' : ℤ)) := by
        simp only [K', Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        rw [show (-(↑n' + 2) : ℤ) = -(↑n' + 1) + (-1) by ring]
        rw [zpow_add₀ h2ne]
        ring
      let δ := D * (2 : ℝ) ^ (-((n' + 2 : ℕ) : ℤ))
      have hδ_pos : 0 < δ := by positivity
      have hδ_le_half : δ ≤ D / 2 := by
        simp only [δ]
        have h1 : (2 : ℝ) ^ (-((n' + 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by
          apply zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2 : ℝ))
          simp only [neg_le_neg_iff, Nat.cast_add, Nat.cast_ofNat]
          have : (1 : ℤ) ≤ (n' : ℤ) + 2 := by omega
          exact this
        calc D * (2 : ℝ) ^ (-((n' + 2 : ℕ) : ℤ))
            ≤ D * (2 : ℝ) ^ (-(1 : ℤ)) := by apply mul_le_mul_of_nonneg_left h1 (le_of_lt hD)
          _ = D * 2⁻¹ := by simp only [zpow_neg_one]
          _ = D / 2 := by ring
      have hδ_le_D : δ ≤ D := le_trans hδ_le_half (by linarith)
      have hhalf_le_D : D / 2 ≤ D := by linarith
      have hhalf_pos : 0 < D / 2 := by linarith
      -- Split the integral
      -- Note: goal has `let δ := D * 2 ^ (-↑(n' + 1 + 1))` which equals our local δ = D * 2 ^ (-↑(n' + 2))
      -- n' + 1 + 1 = n' + 2 definitionally, so we can just intro and use the split directly
      intro δ'
      have hδ'_eq : δ' = δ := rfl
      rw [hδ'_eq]
      have hsplit := entropyIntegralENNRealTrunc_split hδ_le_half hhalf_le_D (s := s)
      rw [hsplit]
      -- Bound each part separately
      -- Part 1: (D/2, D] ≤ (D/2) * f(D/2) (this becomes the k=0 term after reindexing)
      have hbound_upper : ∀ x ∈ Set.Ioc (D / 2) D,
          dudleyIntegrand x s ≤ dudleyIntegrand (D / 2) s := by
        intro x hx
        exact dudleyIntegrand_anti_eps_of_totallyBounded hhalf_pos (le_of_lt hx.1) hs
      have h_upper : entropyIntegralENNRealTrunc s (D / 2) D ≤
          ENNReal.ofReal (D / 2) * dudleyIntegrand (D / 2) s := by
        unfold entropyIntegralENNRealTrunc
        calc ∫⁻ eps in Set.Ioc (D / 2) D, dudleyIntegrand eps s
            ≤ ENNReal.ofReal (D - D / 2) * dudleyIntegrand (D / 2) s :=
              setLIntegral_Ioc_le_length_mul_sup hbound_upper
          _ = ENNReal.ofReal (D / 2) * dudleyIntegrand (D / 2) s := by
              congr 1; congr 1; ring
      -- Part 2: (δ, D/2] = ∫ at scale D/2 with K' steps
      -- By IH: entropyIntegralENNRealTrunc s ((D/2) * 2^{-K'}) (D/2) ≤ dyadicRHS_ENNReal s (D/2) K'
      -- Note: δ = (D/2) * 2^{-K'} by hδ_eq
      have h_lower_setup : entropyIntegralENNRealTrunc s δ (D / 2) =
          entropyIntegralENNRealTrunc s ((D / 2) * (2 : ℝ) ^ (-(K' : ℤ))) (D / 2) := by
        congr 1
      have h_IH := IH hK'_ge_1 (D / 2) hhalf_pos
      have h_lower : entropyIntegralENNRealTrunc s δ (D / 2) ≤ dyadicRHS_ENNReal s (D / 2) K' := by
        rw [h_lower_setup]
        exact h_IH
      -- Now combine: LHS ≤ h_lower + h_upper ≤ dyadicRHS at scale D
      calc entropyIntegralENNRealTrunc s δ (D / 2) + entropyIntegralENNRealTrunc s (D / 2) D
          ≤ dyadicRHS_ENNReal s (D / 2) K' + ENNReal.ofReal (D / 2) * dudleyIntegrand (D / 2) s :=
            add_le_add h_lower h_upper
        _ ≤ dyadicRHS_ENNReal s D (K' + 1) :=
            dyadicRHS_ENNReal_half_step hD
        _ = dyadicRHS_ENNReal s D (n' + 2) := rfl
