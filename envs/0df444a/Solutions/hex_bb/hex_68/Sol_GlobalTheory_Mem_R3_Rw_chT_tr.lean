-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.chT_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T05:49:12.938418+00:00
-- url     : https://prove2.me/submissions/d4e231bf-1da2-4457-9119-6aadb3d9de8e

import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReadPk
import Definitions.hex_4c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeRepresentativesPartsOtherLaterStagesStatement
import Definitions.hex_04.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinTypRepCast
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_8e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChainComparisonTransferOtherLaterStages
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_24.Thm_GlobalTheory_CubeFace_face
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_df.hex_67.Thm_GlobalTheory_GLm_Cell_Ov_bb
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_a0.hex_9c.Thm_GlobalTheory_Mem_R3_Tr_chain_CC
import Theorems.hex_db.hex_fd.Thm_GlobalTheory_Mem_R3_Tr_chain_CCP
import Theorems.hex_7e.hex_b7.Thm_GlobalTheory_Mem_R3_Tr_chain_CCX
import Theorems.hex_0b.hex_3f.Thm_GlobalTheory_Mem_R3_Tr_chain_CCXP
import Theorems.hex_7a.hex_fd.Thm_GlobalTheory_Mem_R3_Tr_chain_EEc
import Theorems.hex_b0.hex_ee.Thm_GlobalTheory_Mem_R3_Tr_chain_ioC
import Theorems.hex_ba.hex_af.Thm_GlobalTheory_Mem_R3_Tr_chain_ioX
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_1a.hex_95.Thm_GlobalTheory_T_typeRepresentativesParts_otherLaterStages
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.R3.Rw
theorem io_aux {β γ : Type*} {f : β → γ} {z z' : β} {r : γ} (hz : z = z') (h : r = f z) : r = f z' := h.trans (congrArg f hz)
theorem _root_.solution : ∀ (B : Base) (C : Cols B) (a b : Late B C) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (Ks : Type) [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL] (A : FamIn a.D.what₂.LL G Pl0 T a.D.R.m) (R : RealDat a.D A Ks) (F : Face a.D A) (y : Hd R) (y' : HdB b R), Same b y y' → ∀ (bb : Bool) (Φ : Type) (rep : Φ → _) (Top : C.Tup → Hs) (c : ChD C.Tup Φ B.R.m Top) jA (t : ChT y F bb rep (Top := Top) jA c) jA', HEq jA' jA → ∃ t' : @ChT b.D G _ _ Pl0 T (famM b A) Ks _ _ (alg b iK) (real b R) y' (face b F) bb Φ ((rep)) Top jA' c, letI := alg b iK; HEq t'.jE t.jE ∧ HEq t'.jM t.jM ∧ HEq t'.jX t.jX := by
  intro B C a b G _ _ Pl0 T Ks _ _ iK A R F y y' hS bb Φ rep Top c jA t jA' hjA
  have hP := (GlobalTheory.T.typeRepresentativesParts_otherLaterStages B C a b G Pl0 T Ks A R F y y' hS).2.1
  obtain ⟨htup, htupT, hPY, hPW⟩ := hS
  rcases y' with ⟨tup', tupT', tupT_tup', tup0', hm', hTop', hinj', PY', PW', ιW', isomFin', frameMatch', hF', stdPsi'⟩
  have e1 : tup' = (y.tup) := eq_of_heq ((htup))
  have e2 : tupT' = (y.tupT) := eq_of_heq ((htupT))
  subst e1 e2
  have e3 : jA' = (jA) := eq_of_heq ((hjA))
  subst e3
  have hCC := chain_CC b F y.tupT y.hm y.hTop
  have hCCX := chain_CCX b F y.tupT y.hm y.hTop
  have hCCP := chain_CCP b F y.tupT y.hm y.hTop
  have hCCXP := chain_CCXP b F y.tupT y.hm y.hTop
  have hEEc := chain_EEc b F y.tupT y.hm y.hTop
  letI := alg b iK
  refine ⟨{
    jE := (t.jE)
    jM := (t.jM)
    jX := (t.jX)
    jE_inj := (t.jE_inj)
    jE_range := by
      have e : LinearMap.range t.jE = _ := t.jE_range.trans (congrFun hEEc bb)
      apply e
    jE_ip := (t.jE_ip)
    jM_inj := (t.jM_inj)
    jM_range := fun μ hU j h1 h2 => by
      let μa : a.D.what₂.Tup := (μ)
      have hUa : y.Us μa := (hU)
      have h2a : j ≤ a.D.R.m - 1 := (h2)
      have e : LinearMap.range (t.jM μa j) = _ := (t.jM_range μa hUa j h1 h2a).trans (congrFun (congrFun (congrFun hCCP bb) μa) j)
      apply e
    jM_ip := (t.jM_ip)
    jX_inj := (t.jX_inj)
    jX_range := fun μ hU => by
      let μa : a.D.what₂.Tup := (μ)
      have hUa : y.Us μa := (hU)
      have e : LinearMap.range (t.jX μa) = _ := (t.jX_range μa hUa).trans (congrFun (congrFun hCCXP bb) μa)
      apply e
    jX_ip := (t.jX_ip)
    io0 := fun μ hU x v h => by
      let μa : a.D.what₂.Tup := (μ)
      have hUa : y.Us μa := (hU)
      let va : (c.Mult μa 1).T := (v)
      have e := congrFun (congrFun (congrFun hCC bb) μa) 1
      have h0 : t.jM μa 1 va ∈ (y.C F).CC bb μa 1 := cast (congrArg (t.jM μa 1 va ∈ ·) e.symm) ((h))
      have hv := chain_ioC b (R := R) (y.tupT μa) 0 (t.jM μa 1 va) ((h)) h0
      have e1 := t.io0 μa hUa x va h0
      apply io_aux
      case hz => with_unfolding_all (have h0 := hv.symm; apply h0)
      case h => with_unfolding_all apply e1
    io := fun μ hU j h1 h2 x v h => by
      let μa : a.D.what₂.Tup := (μ)
      have hUa : y.Us μa := (hU)
      have h2a : j + 1 ≤ a.D.R.m - 1 := (h2)
      let va : (c.Mult μa (j + 1)).T := (v)
      have e := congrFun (congrFun (congrFun hCC bb) μa) (j + 1)
      have h0 : t.jM μa (j + 1) va ∈ (y.C F).CC bb μa (j + 1) := cast (congrArg (t.jM μa (j + 1) va ∈ ·) e.symm) ((h))
      have hv := chain_ioC b (R := R) (y.tupT μa) j (t.jM μa (j + 1) va) ((h)) h0
      have e1 := t.io μa hUa j h1 h2a x va h0
      apply io_aux
      case hz => with_unfolding_all (have h0 := hv.symm; apply h0)
      case h => with_unfolding_all apply e1
    ioTop := fun μ hU x v v' hvv h => by
      let μa : a.D.what₂.Tup := (μ)
      have hUa : y.Us μa := (hU)
      let va : (c.Mult μa a.D.R.m).T := (v)
      let va' : (c.Mult μa (a.D.R.m - 1 + 1)).T := (v')
      have hvva : HEq va' va := (hvv)
      have e := congrFun (congrFun hCCX bb) μa
      have h0 : t.jX μa (c.multTop μa va) ∈ (y.C F).CCX bb μa := cast (congrArg (t.jX μa (c.multTop μa va) ∈ ·) e.symm) ((h))
      have hv := chain_ioX b (R := R) y.hm y.hTop (y.tupT μa) (t.jX μa (c.multTop μa va)) ((topMult_tr b y.hTop)) ((h)) h0
      have e' := (t.ioTop μa hUa x va va' hvva h0).trans
        (congrArg (fun z => (y.C F).ipP bb μa (a.D.R.m - 1) (t.jM μa (a.D.R.m - 1) x) z) hv.symm)
      apply e'
    junk := (t.junk)
    ft := fun π => by
      rw [eq_of_heq (hP bb (rep π))]
      have h0 := t.ft π
      apply h0
    disj := fun π π' hne => by
      rw [eq_of_heq (hP bb (rep π)), eq_of_heq (hP bb (rep π'))]
      have h0 := t.disj π π' hne
      apply h0
    top := (t.top) }, (HEq.refl t.jE), (HEq.refl t.jM), (HEq.refl t.jX)⟩
end GlobalTheory.Mem.R3.Rw
