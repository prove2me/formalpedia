-- Prove2me | solution 1 for GlobalTheory.BigTop.Fun.SetAtModel.gap_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:48:22.089423+00:00
-- url     : https://prove2.me/submissions/51ab6bb6-fba6-41fa-a746-0b58b52c3de5

import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_80.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeChoiceClausesOfWeakCharacterisationAtFaceAl
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SetAtOfSizeAt
import Theorems.hex_7d.hex_0b.Thm_Formalism_CyclotomicNorms_CycleTypeFiniteOrder_t1
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3b.hex_65.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_t1
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_48.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.SetAtModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.BigTop.Fun.SetAtModel
theorem _root_.solution (D : D7) (B : ℝ) (hB : 1 ≤ B) (hc : Real.sqrt (cloudLen D) ≤ B) (hm : 44 ≤ D.R.m) :
    (gap D 1 : ℝ) ≤ 4 * (D.R.t : ℝ) ^ 7 * B := by
  have h1 := D.R.rank_add_five_le
  have h2 := D.R.three_m_lt_t
  have h3 := D.R.m_add_three_le_k
  have hr : D.R.r + 5 ≤ D.R.t := h1
  have hk : D.R.k ≤ D.R.t := by omega
  set t := D.R.t with ht
  have hN : bigN D ≤ 5 * t ^ 2 := by
    unfold bigN sLen
    have : D.R.m * (t + (D.R.r + 6) + 1) ≤ t * (3 * t) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hn : nRk D ≤ t := by unfold nRk; omega
  have hs : sLen D ≤ 2 * t := by unfold sLen; omega
  have t1 : (132 : ℝ) ≤ t := by exact_mod_cast (by omega : 132 ≤ t)
  have hN' : (bigN D : ℝ) ≤ 5 * (t : ℝ) ^ 2 := by exact_mod_cast hN
  have hn' : (nRk D : ℝ) ≤ t := by exact_mod_cast hn
  have hs' : (sLen D : ℝ) ≤ 2 * t := by exact_mod_cast hs
  have hm' : (D.R.m : ℝ) ≤ t := by exact_mod_cast (by omega : D.R.m ≤ t)
  have hm1 : (1 : ℝ) ≤ D.R.m := by exact_mod_cast (by omega : 1 ≤ D.R.m)
  have a1 : (bigN D : ℝ) ^ 3 ≤ (t : ℝ) ^ 7 := by
    calc (bigN D : ℝ) ^ 3 ≤ (5 * (t : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hN' 3
      _ = 125 * (t : ℝ) ^ 6 := by ring
      _ ≤ t * (t : ℝ) ^ 6 := by gcongr; linarith
      _ = _ := by ring
  have a2 : (nRk D : ℝ) ^ 7 ≤ (t : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) hn' 7
  have a3 : (nRk D : ℝ) ^ 3 ≤ (t : ℝ) ^ 7 :=
    (pow_le_pow_left₀ (by positivity) hn' 3).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have a4 : 132 * (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 7 := by
    calc 132 * (t : ℝ) ^ 3 ≤ t * (t : ℝ) ^ 3 := by gcongr
      _ = (t : ℝ) ^ 4 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have a5 : (t : ℝ) ≤ (t : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have a6 : (t : ℝ) ^ 7 ≤ (t : ℝ) ^ 7 * B := le_mul_of_one_le_right (by positivity) hB
  have a7 : (nRk D : ℝ) ^ 3 * Real.sqrt (cloudLen D) ≤ (t : ℝ) ^ 7 * B := by gcongr
  have a8 : Real.sqrt D.R.m ≤ t := (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)
  have a9 : (nRk D : ℝ) ^ 2 * Real.sqrt D.R.m ≤ (t : ℝ) ^ 3 := by
    calc (nRk D : ℝ) ^ 2 * Real.sqrt D.R.m ≤ (t : ℝ) ^ 2 * t := by gcongr
      _ = _ := by ring
  unfold gap
  push_cast
  refine max_le (max_le ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_) ?_) ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_)
  · linarith
  · linarith
  · linarith
end GlobalTheory.BigTop.Fun.SetAtModel
