-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalRadixOverhead.polynomial_dimension_budget
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T11:23:37.960999+00:00
-- url     : https://prove2.me/submissions/a72d3c61-6ccc-4a91-a2e5-3e56359f43e2

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_ae.hex_31.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryPrincipalDimensions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Definitions.hex_0b.hex_6f.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryRadixOverhead
import Theorems.hex_16.hex_4e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalRadixOverhead_polynomial_radix_budget
import Theorems.hex_f1.hex_a5.Thm_Light_MatAt_congr
import Theorems.hex_6b.hex_b0.Thm_Light_Seg_congr


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalRadixOverhead
open Filter Real Asymptotics WeightedGlobalCoverScale WeightedGlobalPrincipalDimensions
open scoped Topology
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalRadixOverhead
theorem _root_.solution {m : ℕ} (hm : 0 < m) (A K e q : ℝ)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (he : e < q) (d : ℕ) (X : ℕ → ℝ)
    (hX : ∀ n : ℕ, 1 < n → X n ≤ K*(n : ℝ)^e) :
    ∀ᶠ n : ℕ in atTop,
      A*((radixLength m n : ℝ)+1)^d*X n ≤ (n : ℝ)^q := by
  have hb := polynomial_radix_budget hm (A*K) (mul_nonneg hA hK) d (sub_pos.mpr he)
  filter_upwards [hb,eventually_gt_atTop (1 : ℕ)] with n hb hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast lt_trans Nat.zero_lt_one hn
  have hp : 0 ≤ A*((radixLength m n : ℝ)+1)^d := by positivity
  calc
    _ ≤ A*((radixLength m n : ℝ)+1)^d*(K*(n : ℝ)^e) := mul_le_mul_of_nonneg_left (hX n hn) hp
    _ = ((A*K)*((radixLength m n : ℝ)+1)^d)*(n : ℝ)^e := by ring
    _ ≤ (n : ℝ)^(q-e)*(n : ℝ)^e := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hnp.le _)
    _ = _ := by rw [← Real.rpow_add hnp]; congr 1; ring
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalRadixOverhead
