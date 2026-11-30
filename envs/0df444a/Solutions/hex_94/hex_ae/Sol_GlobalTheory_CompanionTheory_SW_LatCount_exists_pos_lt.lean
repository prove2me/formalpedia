-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.LatCount.exists_pos_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:05.560336+00:00
-- url     : https://prove2.me/submissions/b1776cc6-0772-40c5-a6be-b24ae6f646a0

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_7e.hex_39.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaustStatement
import Definitions.hex_e0.hex_bd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RationalTuplesDiscreteCocompactAdelicStatement
import Definitions.hex_a3.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxLatticeCountRatioStatement
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaK
import Definitions.hex_3a.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FlowLatticeCountBounded
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_9b.hex_68.Thm_Bl_FirstLemmaK_goal1
import Theorems.hex_40.hex_06.Thm_Bl_NearbyExistence_goal1
import Theorems.hex_1f.hex_89.Thm_Bl_general_b_fact_alt_form_goal1
import Theorems.hex_f6.hex_0f.Thm_Bl_general_b_fact_left_form_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1
import Theorems.hex_de.hex_23.Thm_Bl_general_b_fact_second_last_goal1
import Theorems.hex_cd.hex_a6.Thm_Bl_general_b_fact_second_rest_goal1
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_27.hex_1d.Thm_P2M_Bl_general_b_fact_second_______goal1_d3261d09d138
import Theorems.hex_15.hex_df.Thm_P2M_Bl_general_b_fact_second______goal1_b283150bff17


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.LatCount
namespace GlobalTheory.CompanionTheory.SW.LatCount
theorem _root_.solution {α : Type} {S : Set α} (hS : S.Finite) (f : α → ℝ) (hf : ∀ x ∈ S, 0 < f x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x ∈ S, r < f x :=
  _root_.Bl.FirstLemmaK.goal1 hS f hf
end GlobalTheory.CompanionTheory.SW.LatCount
