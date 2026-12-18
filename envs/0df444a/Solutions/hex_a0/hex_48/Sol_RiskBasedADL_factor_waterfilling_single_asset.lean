-- Prove2me | solution 1 for RiskBasedADL.factor_waterfilling_single_asset
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:18:52.541486+00:00
-- url     : https://prove2.me/submissions/d7c98cdf-a96b-4136-ad8c-35ee7c1d66c6

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset
import Definitions.hex_92.hex_89.Def_RiskBasedADL_SingleFactor
import Theorems.hex_8a.hex_e4.Thm_RiskBasedADL_single_asset_factor_leverage_affine
import Theorems.hex_fc.hex_23.Thm_RiskBasedADL_single_asset_factor_waterfilling_explicit

open MeasureTheory
open RiskBasedADL

theorem solution {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)
    (h31 : M.Assumption31) (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (k₀ : Fin d) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0) (hv : v k₀ ≠ 0) :
    ∀ η : ℝ, M.BudgetEq P ϵ v η → ∃ xs ∈ M.feasible,
      (∀ i, M.factorLev v i (xs i) = M.ellStar P ϵ v i η) ∧ M.IsOptimal P pT xs := by
  intro η hη
  obtain ⟨hfeas, hopt⟩ := single_asset_factor_waterfilling_explicit M P pT v ϵ h31 h32 h36 k₀ hQ hv η hη
  refine ⟨_, hfeas, fun i => ?_, hopt⟩
  have hY := hfeas.2 i
  rw [(single_asset_factor_leverage_affine M P pT v ϵ h31 h32 h36 k₀ hQ hv i).2.1 _ hY]
  simp only [Pi.single_eq_same]
  have hE : M.E i ≠ 0 := (h32 i).ne'
  field_simp
  ring
