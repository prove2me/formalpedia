-- Prove2me | solution 1 for Formalism.L2.DIV.Arith4S.logG_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:47:10.986792+00:00
-- url     : https://prove2.me/submissions/4ec6152d-15c8-4450-b1a8-7e628fa77f9d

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
import Theorems.hex_5f.hex_9b.Thm_Formalism_L2_DIV_one_le_unitE
import Theorems.hex_f3.hex_19.Thm_Formalism_L2_DIV_Arith4S_unitE_le_rec
import Theorems.hex_f0.hex_05.Thm_Formalism_L2_DIV_Cons_log_card_le_unitE
import Theorems.hex_4c.hex_9e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_m_le
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_33.hex_fe.Thm_Formalism_MainNotions_Lnk_Nc_nonneg
import Theorems.hex_9f.hex_b9.Thm_Formalism_MainNotions_Lnk_m_le
import Theorems.hex_3e.hex_01.Thm_Formalism_MainNotions_Nc_nonneg
import Theorems.hex_ae.hex_d8.Thm_Formalism_MainNotions_WeightDegreeSizes_Nc_nonneg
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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
namespace Formalism.L2.DIV.Arith4S
theorem _root_.solution (hS : SizesAt L) (hc : Fintype.card G = D.what₂.restRowsFiniteGroupCard) :
    Real.log (Fintype.card G : ℝ) ≤ 4 * szPol L ^ 5 * L.sc.b := by
  have h := Formalism.L2.DIV.Cons.log_card_le_unitE (G := G) L hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.1
    0 0 L.Nc (Nc_nonneg L) hc
  have hu := unitE_le_rec L 0 0
  have hm := m_le L
  have hu0 : 0 ≤ (ofRecord D L 0 0).unitE L.Nc := by
    have := one_le_unitE (ofRecord D L 0 0) (Nc_nonneg L); linarith
  have a : (D.R.m : ℝ) * (ofRecord D L 0 0).unitE L.Nc ≤ szPol L * (2 * szPol L ^ 4 * L.sc.b) :=
    mul_le_mul hm hu hu0 (by linarith [one_le_szPol L])
  calc _ ≤ 2 * ((D.R.m : ℝ) * (ofRecord D L 0 0).unitE L.Nc) := h
    _ ≤ 2 * (szPol L * (2 * szPol L ^ 4 * L.sc.b)) := by linarith
    _ = 4 * szPol L ^ 5 * L.sc.b := by ring
end Formalism.L2.DIV.Arith4S
