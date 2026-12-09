-- Prove2me | solution 1 for Formalism.L2.DIV.Arith4S.initialBound_le_cube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:38:07.263709+00:00
-- url     : https://prove2.me/submissions/6bf43365-34ef-450b-843d-fb545ba7697b

import Mathlib
import Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
import Definitions.hex_d1.hex_90.Def_Formalism_LocalToGlobal_Divisibility_TwistedPlaceEtaSumLeExtended
import Definitions.hex_a0.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEightAlt
import Definitions.hex_59.hex_67.Def_Formalism_LocalToGlobal_Divisibility_SmallTies
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Definitions.hex_29.hex_d8.Def_Formalism_LocalToGlobal_Divisibility_EigenvalueSumLeClosedOf
import Theorems.hex_6f.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_one_le_b
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_f2.hex_a0.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_L_le
import Theorems.hex_67.hex_7a.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_le
import Theorems.hex_4c.hex_9e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_m_le
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_d0.hex_57.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sc_L_pos
import Theorems.hex_98.hex_02.Thm_Formalism_MainNotions_DIV_one_le_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f6.hex_9f.Thm_Formalism_MainNotions_Lnk_f_le
import Theorems.hex_9f.hex_b9.Thm_Formalism_MainNotions_Lnk_m_le
import Theorems.hex_e4.hex_c4.Thm_Formalism_MainNotions_Lnk_one_le_b
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_64.hex_91.Thm_GZeroLogBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Arith4S
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open NumberField IsDedekindDomain
open Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
namespace Formalism.L2.DIV.Arith4S
theorem _root_.solution : L.B0 ≤ szPol L ^ 3 * L.sc.b := by
  have e : L.B0 = (D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L := rfl
  rw [e]
  have hf := f_le L; have hm := m_le L; have hL := L_le L
  have hb := one_le_b L
  have h0 : (0:ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have h1 : (0:ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have hL0 := (sc_L_pos L).le
  have : (D.R.f : ℝ) * D.R.m * L.sc.L ≤ szPol L * szPol L * szPol L :=
    mul_le_mul (mul_le_mul hf hm h1 (by linarith [one_le_szPol L])) hL hL0 (by nlinarith [one_le_szPol L])
  nlinarith
end Formalism.L2.DIV.Arith4S
