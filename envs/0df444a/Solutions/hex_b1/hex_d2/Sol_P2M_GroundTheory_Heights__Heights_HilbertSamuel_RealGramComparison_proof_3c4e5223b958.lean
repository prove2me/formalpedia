-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_proof_3c4e5223b958
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:44:27.911835+00:00
-- url     : https://prove2.me/submissions/d1d928ac-ddeb-4f1b-9de2-5e953f76367a

import Mathlib
import Definitions.hex_7c.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealGramComparison
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_74.hex_93.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_BergmanDerivSt
import Definitions.hex_e7.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRealGramComparison
import Theorems.hex_fa.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_abs_sub_le_75882a90db7c
import Theorems.hex_d7.hex_02.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_rank_le_ae97479c045a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
open MvPolynomial MeasureTheory Filter Asymptotics Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder ComplexConjugate Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
theorem _root_.solution (hR : ResolutionSupBound.Statement) (hP : ProjectionBounds.Statement)
    (hF : PullFSExtension.Statement) : RealGramComparison.Statement := by
  intro D Ω _ _ κ _ d e hfr
  obtain ⟨K, hK1, hK⟩ := abs_sub_le hR d
  obtain ⟨A, hA0, hA⟩ := rank_le hP hF d e hfr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogK := Real.log_nonneg hK1
  set B := (Real.log 2 + Real.log K) / Real.log 2 + D with hB
  have hB0 : 0 ≤ B := by positivity
  refine IsBigO.of_bound (A * 2 ^ D * B) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn0 := Real.log_nonneg hn1
  have hlog21 : Real.log 2 ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
  have hlogn : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have hlog1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hL : Real.log 2 + Real.log K + D * Real.log n ≤ B * Real.log ((n : ℝ) + 1) := by
    have h1 : Real.log 2 + Real.log K ≤ (Real.log 2 + Real.log K) / Real.log 2 * Real.log ((n : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      nlinarith
    have h2 : (D : ℝ) * Real.log n ≤ D * Real.log ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg _)
    rw [hB, add_mul]
    linarith
  have hL0 : 0 ≤ Real.log 2 + Real.log K + D * Real.log n := by positivity
  have hpow : ((n : ℝ) + 1) ^ D ≤ 2 ^ D * (n : ℝ) ^ D := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) D
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ D * Real.log ((n : ℝ) + 1))]
  calc |resChi d n - resCChi d n|
      ≤ (finrank ℤ (sec ℤ d.x n) : ℝ) * (Real.log 2 + Real.log K + D * Real.log n) := hK n hn
    _ ≤ (A * ((n : ℝ) + 1) ^ D) * (B * Real.log ((n : ℝ) + 1)) :=
        mul_le_mul (hA n) hL hL0 (by positivity)
    _ ≤ (A * (2 ^ D * (n : ℝ) ^ D)) * (B * Real.log ((n : ℝ) + 1)) := by
        gcongr
    _ = A * 2 ^ D * B * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1)) := by ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
