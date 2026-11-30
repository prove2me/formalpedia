-- Prove2me | solution 1 for Formalism.L2.SG.BesselDiscreteSeries.thrStar_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T17:15:24.145422+00:00
-- url     : https://prove2.me/submissions/88583eb9-f2c5-47a3-99ba-889691127746

import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_DoubleCosetDecomposition
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.BesselDiscreteSeries
open Formalism.FourierDecayAlt.ThreeDimData
namespace Formalism.L2.SG.BesselDiscreteSeries
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (ε : Fin n → Bool) :
    ReciprocityTheory.ChartRestriction.DS.thrStar ε ≤ 32 * (n : ℝ) ^ 3 := by
  have hp : (ReciprocityTheory.ChartRestriction.DS.pOf ε : ℝ) ≤ n := by
    have : ReciprocityTheory.ChartRestriction.DS.pOf ε ≤ n := by
      unfold ReciprocityTheory.ChartRestriction.DS.pOf
      calc (Finset.univ.filter fun a => ε a = true).card ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = n := Finset.card_fin n
    exact_mod_cast this
  have hq : (ReciprocityTheory.ChartRestriction.DS.qOf ε : ℝ) ≤ n := by
    have : ReciprocityTheory.ChartRestriction.DS.qOf ε ≤ n := by
      unfold ReciprocityTheory.ChartRestriction.DS.qOf
      calc (Finset.univ.filter fun a => ε a = false).card ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = n := Finset.card_fin n
    exact_mod_cast this
  have hq0 : (ReciprocityTheory.ChartRestriction.DS.S7.q0 ε : ℝ) ≤ n := by
    have : ReciprocityTheory.ChartRestriction.DS.S7.q0 ε ≤ n := by
      unfold ReciprocityTheory.ChartRestriction.DS.S7.q0
      exact le_trans (min_le_right _ _) (by exact_mod_cast hq)
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) ≤ ReciprocityTheory.ChartRestriction.DS.pOf ε := Nat.cast_nonneg _
  have hqq0 : (0 : ℝ) ≤ ReciprocityTheory.ChartRestriction.DS.qOf ε := Nat.cast_nonneg _
  have hq00 : (0 : ℝ) ≤ ReciprocityTheory.ChartRestriction.DS.S7.q0 ε := Nat.cast_nonneg _
  have hsq : Real.sqrt (2 * (ReciprocityTheory.ChartRestriction.DS.S7.q0 ε : ℝ)) ≤ 2 * n := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hn22 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := by ring
      _ ≤ (n : ℝ) ^ 2 * n := mul_le_mul_of_nonneg_left hn1 (by positivity)
      _ = (n : ℝ) ^ 3 := by ring
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
  unfold ReciprocityTheory.ChartRestriction.DS.thrStar
  apply max_le
  · have : (n : ℝ) * ReciprocityTheory.ChartRestriction.DS.pOf ε * ReciprocityTheory.ChartRestriction.DS.qOf ε ≤ (n : ℝ) ^ 3 := by
      have h1 : (n : ℝ) * ReciprocityTheory.ChartRestriction.DS.pOf ε ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hp (by positivity)
      calc (n : ℝ) * ReciprocityTheory.ChartRestriction.DS.pOf ε * ReciprocityTheory.ChartRestriction.DS.qOf ε ≤ (n : ℝ) * n * n :=
            mul_le_mul h1 hq hqq0 (by positivity)
        _ = (n : ℝ) ^ 3 := by ring
    nlinarith
  · have h1 : 16 * (n : ℝ) * ReciprocityTheory.ChartRestriction.DS.S7.q0 ε ≤ 16 * (n : ℝ) ^ 3 := by
      have : (n : ℝ) * ReciprocityTheory.ChartRestriction.DS.S7.q0 ε ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
end Formalism.L2.SG.BesselDiscreteSeries
