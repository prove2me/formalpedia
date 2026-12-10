-- Prove2me | solution 1 for Formalism.L2.DIV.Arith4S.main_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:45:43.476646+00:00
-- url     : https://prove2.me/submissions/99c3f585-0ca4-434f-b291-ff2eee5ce435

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
import Theorems.hex_34.hex_66.Thm_Formalism_L2_DIV_Arith4S_main_le_RN
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_52.hex_3a.Thm_Formalism_L2_DIV_ofRecord_La
import Theorems.hex_6f.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_one_le_b
import Theorems.hex_fe.hex_2e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_La_bounds
import Theorems.hex_67.hex_7a.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_le
import Theorems.hex_fe.hex_09.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_le
import Theorems.hex_4c.hex_9e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_m_le
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_98.hex_02.Thm_Formalism_MainNotions_DIV_one_le_b
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f6.hex_9f.Thm_Formalism_MainNotions_Lnk_f_le
import Theorems.hex_9f.hex_b9.Thm_Formalism_MainNotions_Lnk_m_le
import Theorems.hex_e4.hex_c4.Thm_Formalism_MainNotions_Lnk_one_le_b
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
theorem _root_.solution (hS : SizesAt L) {J : Type} [Fintype J] (eJ : J ≃ Fin (ofRecord D L Del h0).R.m)
    (δ : Code (ofRecord D L Del h0)) (Tl : ℕ) (Nc lam0 C0 ce Ch Sw C1 : ℝ)
    (H : (ofRecord D L Del h0).NumFacts δ Nc lam0 C0 ce Ch Sw C1) :
    (∑ j, ∑ ρ, (RecNums.ofNum (ofRecord D L Del h0) eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).pq j *
        (RecNums.ofNum (ofRecord D L Del h0) eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).w j ρ *
        (RecNums.ofNum (ofRecord D L Del h0) eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).logOm) ≤ 16 * szPol L ^ 4 * L.sc.b := by
  refine (main_le_RN _).trans ?_
  show (D.R.m : ℝ) * ((D.R.f : ℝ) * (((D.R.k : ℝ) + D.R.m) * (2 * L.sc.b) * (ofRecord D L Del h0).La)) ≤ _
  rw [ofRecord_La]
  have hf := f_le L; have hm := m_le L; have hk := k_le L
  obtain ⟨hLa0, hLa⟩ := La_bounds hS.1 hS.2.2.1 hS.2.2.2.2.2.2.1
  have hb := one_le_b L
  have hP := one_le_szPol L
  have h0 : (0:ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have h1 : (0:ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have h2 : (0:ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have a1 : ((D.R.k : ℝ) + D.R.m) * (2 * L.sc.b) * L.La ≤ (2 * szPol L) * (2 * L.sc.b) * (4 * szPol L) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hLa hLa0 (by positivity)
  have a2 : (D.R.f : ℝ) * (((D.R.k : ℝ) + D.R.m) * (2 * L.sc.b) * L.La) ≤
      szPol L * ((2 * szPol L) * (2 * L.sc.b) * (4 * szPol L)) := mul_le_mul hf a1 (by positivity) (by positivity)
  have a3 : (D.R.m : ℝ) * ((D.R.f : ℝ) * (((D.R.k : ℝ) + D.R.m) * (2 * L.sc.b) * L.La)) ≤
      szPol L * (szPol L * ((2 * szPol L) * (2 * L.sc.b) * (4 * szPol L))) := mul_le_mul hm a2 (by positivity) (by positivity)
  calc _ ≤ szPol L * (szPol L * ((2 * szPol L) * (2 * L.sc.b) * (4 * szPol L))) := a3
    _ = 16 * szPol L ^ 4 * L.sc.b := by ring
end Formalism.L2.DIV.Arith4S
