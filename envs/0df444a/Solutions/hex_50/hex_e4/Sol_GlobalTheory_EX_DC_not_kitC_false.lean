-- Prove2me | solution 1 for GlobalTheory.EX.DC.not_kitC_false
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:21:48.903083+00:00
-- url     : https://prove2.me/submissions/a9a0a447-ab50-4479-8673-040c2c2f9846

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_6d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitConstantsParameterConditionsLarge
import Definitions.hex_b2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsStdLarge
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_7f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MPowFiveMulFMulLLe
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_1a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InjectiveOfOrder
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_f3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneModEqOneAndOfDvd
import Definitions.hex_b4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneIffOfSqrt
import Definitions.hex_4d.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeCoprimeSmallConductor
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8e.hex_39.Thm_GlobalTheory_EX_Scales_exists_mem
import Theorems.hex_01.hex_6f.Thm_GlobalTheory_EX_exists_std_large


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DC
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
namespace GlobalTheory.EX.DC
theorem _root_.solution : ¬ KitC (fun _ _ _ _ _ _ _ _ _ => False) := by
  rintro ⟨la, hla, ε0, h0, h⟩
  obtain ⟨eps, he, e1, he1⟩ : ∃ eps : ℝ, 0 < eps ∧ eps ≤ ε0 ∧ eps < 1 / 52 :=
    ⟨min ε0 (1 / 53), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨CT2, C8, K0, h8, h⟩ := h eps he e1 he1
  obtain ⟨C, hC, hT, hP, hL, -⟩ := exists_std_large K0 K0 CT2 C8 h8
  obtain ⟨c1, h⟩ := h C hC hT hP hL
  obtain ⟨c2, h⟩ := h c1 le_rfl
  obtain ⟨C5, Cb, x0, -, -, S, h⟩ := h c2 le_rfl
  obtain ⟨s, hs, hx, hm⟩ := S.exists_mem hla.le he he1 x0
  obtain ⟨k, hk⟩ := h s hs hx hm
  exact k.ne.elim fun i => (hk i).1
end GlobalTheory.EX.DC
