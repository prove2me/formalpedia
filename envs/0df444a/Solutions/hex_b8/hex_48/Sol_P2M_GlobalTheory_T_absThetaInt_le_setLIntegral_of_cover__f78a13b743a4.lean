-- Prove2me | solution 1 for P2M_GlobalTheory_T_absThetaInt_le_setLIntegral_of_cover__f78a13b743a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T03:59:29.110603+00:00
-- url     : https://prove2.me/submissions/1b86cc6e-e2e7-46c7-9ffa-5df7e98d6d5e

import Mathlib
import Definitions.hex_41.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsThetaIntLeSetLIntegralOfCover
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_21.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsThetaIntLeSetLIntegralOfCoverStatement
import Theorems.hex_10.hex_25.Thm_GlobalTheory_AbsThetaQuot_absThetaInt_le_setLIntegral_of_cover
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (n : ℕ) (ν : Measure (GA D V)), ν.IsHaarMeasure → ∀ φ : Mx D V.rank n → ℂ, Continuous φ → ∀ S : Set (GA D V), MeasurableSet S → (∀ g, ∃ γ ∈ GQ V, ∃ s ∈ S, g = γ * s) → GlobalTheory.SiegelFormula.absThetaInt V ν φ ≤ ∫⁻ g in S, GlobalTheory.SiegelFormula.absTheta V φ g ∂ν := by
  first | exact @GlobalTheory.AbsThetaQuot.absThetaInt_le_setLIntegral_of_cover | exact GlobalTheory.AbsThetaQuot.absThetaInt_le_setLIntegral_of_cover | (intros; apply GlobalTheory.AbsThetaQuot.absThetaInt_le_setLIntegral_of_cover <;> assumption)
end _root_.GlobalTheory.T
