-- Prove2me | solution 1 for Formalism.L2.S.Pv.PeriodG.thrStar_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T17:15:10.838558+00:00
-- url     : https://prove2.me/submissions/7c6fc167-a41c-4dde-be92-29ecd3c10dcd

import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_bf.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_GrowthSphericalBound
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.PeriodG
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.BesselSplit
variable {k r : ℕ}
namespace Formalism.L2.S.Pv.PeriodG
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) :
    ReciprocityTheory.ChartRestriction.DS.thrStar ε ≤ (n : ℝ) ^ 3 + 16 * (n : ℝ) ^ 2 + 16 * (n : ℝ) + 8 := by
  unfold ReciprocityTheory.ChartRestriction.DS.thrStar
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp : (ReciprocityTheory.ChartRestriction.DS.pOf ε : ℝ) ≤ n := by
    have : ReciprocityTheory.ChartRestriction.DS.pOf ε ≤ n := by
      unfold ReciprocityTheory.ChartRestriction.DS.pOf
      exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le
    exact_mod_cast this
  have hq : (ReciprocityTheory.ChartRestriction.DS.qOf ε : ℝ) ≤ n := by
    have : ReciprocityTheory.ChartRestriction.DS.qOf ε ≤ n := by
      unfold ReciprocityTheory.ChartRestriction.DS.qOf
      exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le
    exact_mod_cast this
  have hq0 : (ReciprocityTheory.ChartRestriction.DS.S7.q0 ε : ℝ) ≤ n := by
    have h0 : ReciprocityTheory.ChartRestriction.DS.S7.q0 ε ≤ ReciprocityTheory.ChartRestriction.DS.pOf ε := min_le_left _ _
    have h0' : (ReciprocityTheory.ChartRestriction.DS.S7.q0 ε : ℝ) ≤ ReciprocityTheory.ChartRestriction.DS.pOf ε := by exact_mod_cast h0
    linarith
  have hq00 : (0 : ℝ) ≤ ReciprocityTheory.ChartRestriction.DS.S7.q0 ε := Nat.cast_nonneg _
  have hs : √(2 * (ReciprocityTheory.ChartRestriction.DS.S7.q0 ε : ℝ)) ≤ n + 1 := by
    calc √(2 * (ReciprocityTheory.ChartRestriction.DS.S7.q0 ε : ℝ)) ≤ √(((n : ℝ) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = n + 1 := Real.sqrt_sq (by linarith)
  have hpq : (ReciprocityTheory.ChartRestriction.DS.pOf ε : ℝ) * ReciprocityTheory.ChartRestriction.DS.qOf ε ≤ n * n :=
    mul_le_mul hp hq (Nat.cast_nonneg _) hn
  apply max_le
  · nlinarith [mul_le_mul_of_nonneg_left hpq hn]
  · nlinarith [mul_le_mul_of_nonneg_left hq0 hn]
end Formalism.L2.S.Pv.PeriodG
