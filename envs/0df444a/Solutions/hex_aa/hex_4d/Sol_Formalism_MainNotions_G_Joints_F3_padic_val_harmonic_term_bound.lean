-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.F3.padic_val_harmonic_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:42:05.827135+00:00
-- url     : https://prove2.me/submissions/26868ab0-bcd0-4853-ab3f-f3b849ef923c

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Theorems.hex_ed.hex_2c.Thm_Formalism_MainNotions_G_Joints_F3_harm_eq
import Theorems.hex_b1.hex_49.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_neg
import Theorems.hex_b2.hex_97.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_neg
import Theorems.hex_0c.hex_8e.Thm_Formalism_GrowthSums_padicValHarmonicPowerSumDivLowerBound
import Theorems.hex_85.hex_77.Thm_Formalism_MainNotions_G_Joints_HomD_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.F3
open Formalism.MainNotions.tableLineDegreeFive
namespace Formalism.MainNotions.G.Joints.F3
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (t : ℕ) :
    ∀ s : ℕ, 1 ≤ s → ((s : ℝ) + 1) / 4 ≤
      (padicValRat p ((-1 : ℚ) ^ (s - 1) * ((p ^ (t + 1) : ℕ) : ℚ) ^ s * harm (p ^ (t + 1)) s / s) : ℝ)
        - 1 / ((p : ℝ) - 1) := by
  intro s hs
  have h := Formalism.GrowthSums.padicValHarmonicPowerSumDivLowerBound p t s hp.out h5 hs
  rw [← harm_eq] at h
  rcases neg_one_pow_eq_or ℚ (s - 1) with h1 | h1
  · rw [h1, one_mul]; exact h
  · rw [h1]
    have : (-1 : ℚ) * ((p ^ (t + 1) : ℕ) : ℚ) ^ s * harm (p ^ (t + 1)) s / s
        = -(((p ^ (t + 1) : ℕ) : ℚ) ^ s * harm (p ^ (t + 1)) s / s) := by ring
    rw [this, padicValRat.neg]; exact h
end Formalism.MainNotions.G.Joints.F3
