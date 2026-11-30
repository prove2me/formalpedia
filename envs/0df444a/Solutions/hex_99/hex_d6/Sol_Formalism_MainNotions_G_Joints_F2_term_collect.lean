-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.F2.term_collect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:26:28.563379+00:00
-- url     : https://prove2.me/submissions/e921f450-abea-4903-8011-a450d31d1f89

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

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.F2
open Formalism.MainNotions.G Formalism.MainNotions.tableLineDegreeFive Finset
namespace Formalism.MainNotions.G.Joints.F2
theorem _root_.solution (P n s : ℕ) :
    ∑ x ∈ Finset.range n ×ˢ Finset.Ico 1 P, (-1 : ℚ) ^ s * ((P : ℚ) * (x.1 : ℚ) / (x.2 : ℚ)) ^ (s + 1) / ((s : ℚ) + 1) =
      (-1 : ℚ) ^ s * (P : ℚ) ^ (s + 1) * harm P (s + 1) / ((s : ℚ) + 1) * powSum (s + 1) n := by
  rw [Finset.sum_product, harm, powSum]
  have : ∀ i ∈ Finset.range n, ∑ y ∈ Finset.Ico 1 P,
      (-1 : ℚ) ^ s * ((P : ℚ) * (i : ℚ) / (y : ℚ)) ^ (s + 1) / ((s : ℚ) + 1) =
      ((-1 : ℚ) ^ s * (P : ℚ) ^ (s + 1) * (∑ y ∈ Finset.Ico 1 P, ((y : ℚ) ^ (s + 1))⁻¹) / ((s : ℚ) + 1)) *
        (i : ℚ) ^ (s + 1) := by
    intro i _
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [div_pow, mul_pow, div_eq_mul_inv ((P : ℚ) ^ (s + 1) * (i : ℚ) ^ (s + 1))]
    ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
end Formalism.MainNotions.G.Joints.F2
