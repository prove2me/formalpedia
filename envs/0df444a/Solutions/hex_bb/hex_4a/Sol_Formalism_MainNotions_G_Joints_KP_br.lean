-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.KP.br
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:02:09.181136+00:00
-- url     : https://prove2.me/submissions/35634ad4-09a8-4bf9-a1f6-b6b31e0cdfa0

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
import Theorems.hex_78.hex_88.Thm_Formalism_MainNotions_G_Joints_KP_semistandard_restrict_interlacing
import Theorems.hex_2a.hex_4d.Thm_Formalism_MainNotions_G_Joints_KP_interlaced_up_mem
import Theorems.hex_b4.hex_08.Thm_Formalism_MainNotions_G_Joints_KP_interlaced_up_down_eq
import Theorems.hex_1f.hex_ca.Thm_Formalism_MainNotions_G_Joints_KP_semistandard_lift_restrict_weight
import Theorems.hex_e2.hex_c1.Thm_Formalism_MainNotions_G_Joints_KP_interlaced_down_up_eq
import Theorems.hex_fa.hex_6b.Thm_Formalism_MainNotions_G_Joints_KP_straight_count_eq_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.KP
open Formalism.GradedWeylDivisibility Finset
namespace Formalism.MainNotions.G.Joints.KP
theorem _root_.solution : BR := by
  intro r ν
  rw [straight_count_eq_card]
  simp_rw [straight_count_eq_card r r]
  rw [← Finset.card_sigma]
  refine Finset.card_nbij' (fun m => ⟨k5aMu m, k5aDown m⟩) (fun x => k5aUp ν x.1 x.2) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hm
    have h := semistandard_restrict_interlacing hm
    rw [Finset.mem_coe, Finset.mem_sigma]
    exact ⟨h.1, (Set.Finite.mem_toFinset _).2 h.2⟩
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_sigma] at hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact interlaced_up_mem hx.1 ((Set.Finite.mem_toFinset _).1 hx.2)
  · intro m hm
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hm
    exact interlaced_up_down_eq hm
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_sigma] at hx
    obtain ⟨μ, m'⟩ := x
    have h2 := (Set.Finite.mem_toFinset _).1 hx.2
    show (⟨k5aMu (k5aUp ν μ m'), k5aDown (k5aUp ν μ m')⟩ : Σ _ : Fin r → ℕ, (Fin r × Fin r →₀ ℕ)) = ⟨μ, m'⟩
    rw [semistandard_lift_restrict_weight ν h2, interlaced_down_up_eq]
end Formalism.MainNotions.G.Joints.KP
