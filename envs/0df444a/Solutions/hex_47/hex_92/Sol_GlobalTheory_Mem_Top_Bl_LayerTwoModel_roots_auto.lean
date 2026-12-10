-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.LayerTwoModel.roots_auto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T11:52:10.879985+00:00
-- url     : https://prove2.me/submissions/820ae814-d84b-4e15-bb74-71a6d444a292

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTiedOfIsRecG
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_95.hex_36.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_pow
import Theorems.hex_03.hex_c9.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_c8.hex_6a.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_pow
import Theorems.hex_f6.hex_21.Thm_Formalism_L2_Col_ChainCounts_qOf_ne_zero
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_7e.hex_89.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_pow
import Theorems.hex_28.hex_cc.Thm_Formalism_L2_Th1_F_TaylorWp_T_pow
import Theorems.hex_56.hex_2d.Thm_Formalism_LT_CoeffP_Bd_pow
import Theorems.hex_b8.hex_3d.Thm_Formalism_LT_LTL_Cong_pow
import Theorems.hex_11.hex_66.Thm_Formalism_LT_LTL_Near_pow
import Theorems.hex_f1.hex_9f.Thm_Formalism_MainNotions_LemmaBAlt_HomD_pow
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_d3.hex_a0.Thm_GlobalTheory_CharVal_MaxV_pow
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_e8.hex_8f.Thm_GlobalTheory_JetConj_JetRel_pow
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_5b.hex_6a.Thm_GlobalTheory_Mem_Col2_TC_IsTw_deep
import Theorems.hex_f4.hex_c2.Thm_GlobalTheory_Mem_Col2_TC_Q_notMem_of_ok
import Theorems.hex_56.hex_7d.Thm_GlobalTheory_Mem_Col2_TC_root_of_ok
import Theorems.hex_6a.hex_62.Thm_GlobalTheory_Mem_PosDirichlet_pow
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_Proof_NormalFormAtPrime_qOf_ne_zero
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.LayerTwoModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
open Formalism.MainNotions.G Formalism.UG Formalism.L2.Forms Formalism.L2.G
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
namespace GlobalTheory.Mem.Top.Bl.LayerTwoModel
theorem _root_.solution (w : ColW B f T) (ht : TC.IsTw w.I) (a) (P) (hP : P ∈ w.I.Q a) :
    ∃ z : B.LL, IsPrimitiveRoot z (Nat.card (𝓞 B.fields.E ⧸ P.asIdeal)) := by
  classical
  obtain ⟨z, hz⟩ := TC.root_of_ok w.ok ht.deep a ⟨P, Finset.mem_union_right _ hP⟩ (TC.Q_notMem_of_ok w.ok a P hP)
  have hq : (Formalism.L2.Col.qOf P : B.fields.E) ≠ 0 := GlobalTheory.Proof.NormalFormAtPrime.qOf_ne_zero P
  have hq0 : Formalism.L2.Col.qOf P ≠ 0 := Nat.cast_ne_zero.1 hq
  have h1 := Complex.isPrimitiveRoot_exp (Formalism.L2.Col.qOf P ^ (2 * B.R.m)) (pow_ne_zero _ hq0)
  rw [← hz] at h1
  have h2 : IsPrimitiveRoot z (Formalism.L2.Col.qOf P ^ (2 * B.R.m)) := h1.of_map_of_injective w.I.glob.σ₀.injective
  have hm : 2 * B.R.m = (2 * B.R.m - 1) + 1 := by have := B.R.two_le_m; omega
  have h3 := h2.pow (Nat.pos_of_ne_zero (pow_ne_zero _ hq0)) (a := Formalism.L2.Col.qOf P ^ (2 * B.R.m - 1)) (b := Formalism.L2.Col.qOf P)
    (by conv_lhs => rw [hm, pow_succ])
  exact ⟨_, h3⟩
end GlobalTheory.Mem.Top.Bl.LayerTwoModel
