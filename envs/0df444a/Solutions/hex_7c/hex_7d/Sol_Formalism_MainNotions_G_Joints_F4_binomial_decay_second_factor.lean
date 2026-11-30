-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.F4.binomial_decay_second_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:37:13.713591+00:00
-- url     : https://prove2.me/submissions/ed0b8214-a125-40e3-ad71-b2250bc1d160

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
import Theorems.hex_75.hex_3f.Thm_Formalism_MainNotions_G_Joints_F4_binomDecay_of_dec
import Theorems.hex_04.hex_50.Thm_Formalism_MainNotions_G_GLWeightTheory_hDec_of
import Theorems.hex_0d.hex_9c.Thm_Formalism_MainNotions_G_GLWeightTheory_hdU_proved
import Theorems.hex_8d.hex_10.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_unitFn_ff
import Theorems.hex_b5.hex_6c.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_unitFn_ft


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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.F4
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.tableLineDegreeFive Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.Joints.F4
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (_h5 : 5 ≤ p) (t : ℕ) :
    ∀ rho : ℕ, rho < p ^ (t + 1) → BinomDecay p (fun n => dUnit (p ^ (t + 1)) n rho) ∧
      BinomDecay p (fun n => (dUnit (p ^ (t + 1)) n rho)⁻¹) := by
  intro rho hr
  have h1 := hDec_of hp.out (hdU_proved hp.out) ⟨t, rho, false, false⟩ hr
  have h2 := hDec_of hp.out (hdU_proved hp.out) ⟨t, rho, false, true⟩ hr
  rw [mah_unitFn_ff] at h1
  rw [mah_unitFn_ft] at h2
  exact ⟨binomDecay_of_dec h1, binomDecay_of_dec h2⟩
end Formalism.MainNotions.G.Joints.F4
