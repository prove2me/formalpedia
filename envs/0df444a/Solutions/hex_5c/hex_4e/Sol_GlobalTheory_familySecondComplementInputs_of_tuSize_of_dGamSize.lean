-- Prove2me | solution 1 for GlobalTheory.familySecondComplementInputs_of_tuSize_of_dGamSize
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:07:02.791637+00:00
-- url     : https://prove2.me/submissions/3d7982ab-3ea4-406a-a0e0-c4662e469b96

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_cc.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleDegreeCountAlongFamilyStatement
import Definitions.hex_ad.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePrimeValuationSumEqLogGapFamilyStatement
import Definitions.hex_27.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagonalRamifiedBoundAlongFamilyStatement
import Definitions.hex_06.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonnegConstDiscriminantTermLeBudgetFamilyAStatement
import Definitions.hex_bb.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimesLossLogSumAdmissibleStatement
import Definitions.hex_39.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleOffTypeFamilyBoundStatement
import Definitions.hex_2c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePrimeSizesLeBudgetFamilyStatement
import Definitions.hex_dc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleComplementTwoAlongFamily
import Theorems.hex_74.hex_ba.Thm_Formalism_BasicNotions_D7_T_ne_g
import Theorems.hex_ac.hex_22.Thm_GlobalTheory_T_admissible_off_type_family_bound
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_T_exists_const_stabiliserLog_bound_along_family
import Theorems.hex_f5.hex_00.Thm_GlobalTheory_T_exists_degreeCountBound_of_eps_lt_one_div_52
import Theorems.hex_a7.hex_dd.Thm_GlobalTheory_T_inertPrimeLossBound_eventually
import Theorems.hex_92.hex_48.Thm_GlobalTheory_T_normDecompositionCond_famP
import Theorems.hex_51.hex_b6.Thm_GlobalTheory_T_typePrime_sizes_le_budget_family
import Theorems.hex_13.hex_b9.Thm_P2M_GlobalTheory_T_offDiagonalRamified_bound_along_family__9370bc4cfa0c
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory
theorem solution : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → TuSize Fm → DGamSize Fm →
    Formalism.MainNotions.WeightDegreeSizes.FamilySecondComplementInputs Fm := by
  intro eps Fm h0 h1 hT hG
  obtain ⟨Cdeg, xd, -, hdeg⟩ := GlobalTheory.T.exists_degreeCountBound_of_eps_lt_one_div_52 Fm h0 h1
  obtain ⟨Cg, xg, hCg, hsz⟩ := GlobalTheory.T.typePrime_sizes_le_budget_family Fm h0 h1 hG Cdeg
  obtain ⟨CT, xT, -, hoT⟩ := GlobalTheory.T.admissible_off_type_family_bound Fm h0 h1 hT
  obtain ⟨CG, xG, -, hoG⟩ := GlobalTheory.T.exists_const_stabiliserLog_bound_along_family Fm h0 h1 hT hG
  obtain ⟨Cd, xD, -, hoD⟩ := GlobalTheory.T.offDiagonalRamified_bound_along_family' Fm h0 h1
  obtain ⟨CI, xI, -, hoI⟩ := GlobalTheory.T.inertPrimeLossBound_eventually Fm h0 h1
  refine ⟨Cdeg, Cg, CT, CG, Cd, CI, max xd (max xg (max xT (max xG (max xD xI)))), hCg, ?_⟩
  intro x hx0 hx i
  have a1 : xd ≤ x := (le_max_left _ _).trans hx0
  have r1 := (le_max_right _ _).trans hx0
  have a2 : xg ≤ x := (le_max_left _ _).trans r1
  have r2 := (le_max_right _ _).trans r1
  have a3 : xT ≤ x := (le_max_left _ _).trans r2
  have r3 := (le_max_right _ _).trans r2
  have a4 : xG ≤ x := (le_max_left _ _).trans r3
  have r4 := (le_max_right _ _).trans r3
  have a5 : xD ≤ x := (le_max_left _ _).trans r4
  have a6 : xI ≤ x := (le_max_right _ _).trans r4
  exact ⟨fun u j h => (Fm.D x i).T_ne_g u j h.symm, GlobalTheory.T.normDecompositionCond_famP Fm x hx i, hdeg x a1 hx i, hsz x a2 hx i,
    hoT x a3 hx i, hoG x a4 hx i, hoD x a5 hx i, hoI x a6 hx i⟩
