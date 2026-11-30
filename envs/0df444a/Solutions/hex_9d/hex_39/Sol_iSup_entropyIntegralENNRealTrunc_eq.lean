-- Prove2me | solution 1 for iSup_entropyIntegralENNRealTrunc_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:25.053268+00:00
-- url     : https://prove2.me/submissions/a4316ea1-3e4b-4469-8013-7bb7ba5e3e14

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution
    {s : Set A} {D : ℝ} (hD : 0 < D) :
    ⨆ K : ℕ, entropyIntegralENNRealTrunc s (D * 2^(-(K:ℤ))) D = entropyIntegralENNReal s D := by
  unfold entropyIntegralENNRealTrunc entropyIntegralENNReal
  apply le_antisymm
  · -- ⨆ K, ∫⁻ on Ioc(δ_K, D] ≤ ∫⁻ on Ioc(0, D]
    apply iSup_le
    intro K
    apply lintegral_mono'
    · apply Measure.restrict_mono
      · intro x hx
        exact ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2⟩
      · exact le_rfl
    · exact fun _ => le_rfl
  · -- Monotone convergence: Ioc(D*2^{-K}, D] increasing with union Ioc(0, D]
    -- δ_K = D * 2^{-K} is decreasing
    have h_delta_anti : StrictAnti (fun K : ℕ => D * (2 : ℝ)^(-(K:ℤ))) := by
      intro K L hKL
      apply mul_lt_mul_of_pos_left _ hD
      -- Need: 2^{-L} < 2^{-K}
      simp only [zpow_neg, zpow_natCast]
      rw [inv_eq_one_div, inv_eq_one_div]
      apply one_div_lt_one_div_of_lt (by positivity)
      have h_nat : (2 : ℕ) ^ K < (2 : ℕ) ^ L := Nat.pow_lt_pow_right (by norm_num) hKL
      exact_mod_cast h_nat

    -- The sets Ioc(D * 2^{-K}, D) are increasing (directed by monotone)
    have h_sets_mono : Monotone (fun K : ℕ => Set.Ioc (D * 2^(-(K:ℤ))) D) := by
      intro K L hKL
      apply Set.Ioc_subset_Ioc_left
      rcases eq_or_lt_of_le hKL with rfl | hKL
      · exact le_refl _
      · exact le_of_lt (h_delta_anti hKL)

    -- The union of Ioc(D * 2^{-K}, D) equals Ioc(0, D)
    have h_union : ⋃ K : ℕ, Set.Ioc (D * 2^(-(K:ℤ))) D = Set.Ioc 0 D := by
      ext x
      constructor
      · intro hx
        simp only [Set.mem_iUnion, Set.mem_Ioc] at hx
        obtain ⟨K, hK⟩ := hx
        exact ⟨lt_of_le_of_lt (by positivity) hK.1, hK.2⟩
      · intro hx
        simp only [Set.mem_iUnion, Set.mem_Ioc] at *
        have h_tends : Filter.Tendsto (fun K : ℕ => D * 2^(-(K:ℤ))) Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun K : ℕ => (2 : ℝ)^(-(K:ℤ))) Filter.atTop (nhds 0) := by
            simp only [zpow_neg, zpow_natCast]
            -- (2^K)⁻¹ = (1/2)^K
            have h_eq : ∀ K : ℕ, ((2 : ℝ) ^ K)⁻¹ = (1/2 : ℝ) ^ K := by
              intro K
              rw [one_div, inv_pow]
            simp only [h_eq]
            exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
              (by norm_num : (1 : ℝ) / 2 < 1)
          convert Filter.Tendsto.const_mul D h1 using 1
          simp only [mul_zero]
        -- Find K such that D * 2^{-K} < x
        have h_ev := (Metric.tendsto_atTop.mp h_tends (x / 2) (by linarith))
        obtain ⟨K, hK⟩ := h_ev
        use K
        specialize hK K (le_refl K)
        simp only [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ D * 2^(-(K:ℤ)))] at hK
        constructor
        · linarith
        · exact hx.2

    -- Apply setLIntegral_iUnion_of_directed
    rw [← h_union]
    have h_directed : Directed (· ⊆ ·) (fun K : ℕ => Set.Ioc (D * 2^(-(K:ℤ))) D) :=
      h_sets_mono.directed_le
    rw [MeasureTheory.setLIntegral_iUnion_of_directed (dudleyIntegrand · s) h_directed]
