-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.joint_types_corollary_sentences
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:15:50.816308+00:00
-- url     : https://prove2.me/submissions/1d5ea141-51d5-46e0-abae-9a1f304c6a4c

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
import Theorems.hex_d1.hex_87.Thm_Formalism_MainNotions_G_Joints_F6_c1
import Theorems.hex_f8.hex_fd.Thm_Formalism_MainNotions_G_Joints_F6_c2
import Theorems.hex_1a.hex_99.Thm_Formalism_MainNotions_G_Joints_F6_c3
import Theorems.hex_f9.hex_55.Thm_Formalism_MainNotions_G_Joints_F6_c8
import Theorems.hex_f8.hex_4d.Thm_Formalism_MainNotions_G_Joints_F7_clause4
import Theorems.hex_a3.hex_fb.Thm_Formalism_MainNotions_G_Joints_F7_clause5
import Theorems.hex_1e.hex_ce.Thm_Formalism_MainNotions_G_Joints_F7_clause6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.tableLineDegreeFive.FilteredProjectionCriterion D := by
  intro p n' O _ _ _ S hG n _ ι _ LL N Ss hmono
  exact ⟨F6.c1 O n ι LL, F6.c2 O n ι LL, F6.c3 p n' O S hG n ι LL N Ss, fun ee hee =>
    ⟨F7.clause4 D p n' O S hG n ι LL N Ss hmono ee hee, F7.clause5 D p n' O S hG n ι LL N Ss hmono ee hee,
      F7.clause6 D p n' O S hG n ι LL N Ss hmono ee hee, F6.c8 p n' O S hG n ι LL N Ss⟩⟩
end Formalism.MainNotions.G.Joints
