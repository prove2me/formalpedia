-- Prove2me | solution 1 for Formalism.L2.Th1.D.SubstitutionCoefficientLemmas.inS_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:11:45.626814+00:00
-- url     : https://prove2.me/submissions/5347dd06-384a-4569-ae45-303ceac17213

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_c6.hex_29.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_IntegralPartAtVariable
import Theorems.hex_2f.hex_93.Thm_Formalism_L2_Th1_D_SubstitutionCoefficientLemmas_integral_part_at_variable
import Theorems.hex_cd.hex_a0.Thm_Formalism_L2_Th1_D_InverseCommuting_sim_add
import Theorems.hex_d7.hex_fc.Thm_Formalism_L2_Th1_D_InverseCommuting_sim_symm
import Theorems.hex_e0.hex_b4.Thm_Formalism_L2_Th1_D_InverseCommuting_sim_trans
import Theorems.hex_56.hex_04.Thm_Formalism_L2_Th1_D_frobSq
import Theorems.hex_f0.hex_9f.Thm_Formalism_L2_Th1_D_ipClosure
import Theorems.hex_80.hex_48.Thm_Formalism_L2_Th1_D_pairRules


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 UnrOK IsLawOfLog BetaHyp frobVar)
open MvPowerSeries
open Formalism.L2.Th1.D.SubstitutionCoefficientLemmas
open Pair InverseCommuting
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable {l : ℕ} {σ : K →+* K} {F be0 : MvPowerSeries (Fin 2) K}
namespace Formalism.L2.Th1.D.SubstitutionCoefficientLemmas
theorem _root_.solution (hU : UnrOK K l σ) (hF : IsLawOfLog l F) (hF1 : F1 F be0) {α β : K}
    (hα : InS l σ be0 α) (hβ : InS l σ be0 β) : InS l σ be0 (α + β) := by
  obtain ⟨hadd1, hadd2, -⟩ := pairRules K l σ hU F hF be0 hF1 (Fin 2)
  obtain ⟨-, -, hmul⟩ := ipClosure K l σ (Fin 2)
  have hσ1 := (frobSq K l σ hU).2
  have hG := integral_part_at_variable hU.1 σ (0 : Fin 2)
  have hH := integral_part_at_variable hU.1 σ (1 : Fin 2)
  refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hα.1 hβ.1), ?_, ?_⟩
  · rw [map_add, map_add, hα.2.1, hβ.2.1]
  · rw [map_add σ, map_add C, map_add C, add_mul, add_mul]
    refine sim_trans (hadd1 _ _ _ (hmul α _ hα.1 hα.2.1 hG) (hmul β _ hβ.1 hβ.2.1 hG) hH) ?_
    refine sim_trans (sim_add hα.2.2 hβ.2.2) (sim_symm ?_)
    exact hadd2 _ _ _ hG (hmul (σ α) _ (hσ1 α hα.1) (by rw [hα.2.1]) hH)
      (hmul (σ β) _ (hσ1 β hβ.1) (by rw [hβ.2.1]) hH)
end Formalism.L2.Th1.D.SubstitutionCoefficientLemmas
