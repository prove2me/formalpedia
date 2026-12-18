-- Prove2me | solution 1 for GlobalTheory.Mem.Top.KerOne.CertEq.TopStep.stepTies_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:33:52.185607+00:00
-- url     : https://prove2.me/submissions/f135382c-9843-4217-81b4-8d7f244fcdee

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Definitions.hex_f5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepTiesD
import Definitions.hex_7f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BaseLatticeSelfDualOfLocalEq
import Definitions.hex_45.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChartTies3Site
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChiFinOfGlevH
import Definitions.hex_03.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnifPow
import Definitions.hex_b4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DetIntOfLevel
import Definitions.hex_1d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChainChartLocalUnitCharacterCompatibleLeve
import Definitions.hex_c5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChiDValuesAndCcTop
import Definitions.hex_ad.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedChainChartLevelCharactersRational
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
import Definitions.hex_f0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberFormsLayerTopStepChartConditions
import Theorems.hex_42.hex_65.Thm_GlobalTheory_Mem_Top_KerOne_CertEq_TopStep_stab_frB
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_e4.hex_b2.Thm_Formalism_L2_G_bad_notOver
import Theorems.hex_bf.hex_63.Thm_Formalism_L2_G_setting
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_9e.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_base
import Theorems.hex_71.hex_68.Thm_Formalism_MainNotions_G_ChartsLv_sameU_of
import Theorems.hex_d5.hex_8d.Thm_Formalism_MainNotions_G_CmpJ_gramN_apply
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_b2.hex_6f.Thm_GlobalTheory_ChiRatStd_chiRatAll_of_reads
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_b1.hex_98.Thm_GlobalTheory_LocalData_resChar_prime
import Theorems.hex_6c.hex_b7.Thm_GlobalTheory_Mass_UnimodLoc_gram
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full
import Theorems.hex_79.hex_9e.Thm_GlobalTheory_Mem_ChiDVal_chiD_values_and_cc_top
import Theorems.hex_cf.hex_76.Thm_GlobalTheory_Mem_Col2_Crd_Ortho_gram
import Theorems.hex_1e.hex_29.Thm_GlobalTheory_Mem_Top_KerTwPsi_exists_psiTiedJ
import Theorems.hex_2a.hex_9e.Thm_GlobalTheory_Port_T_not_mem
import Theorems.hex_19.hex_55.Thm_GlobalTheory_Port_baseEx_of
import Theorems.hex_af.hex_02.Thm_GlobalTheory_Port_base_lattice_self_dual_of_chain
import Theorems.hex_00.hex_9c.Thm_GlobalTheory_Port_chRat_ofChiD
import Theorems.hex_3a.hex_9e.Thm_GlobalTheory_Port_chi_fin_top
import Theorems.hex_2d.hex_48.Thm_GlobalTheory_Port_formsInMem_top
import Theorems.hex_44.hex_a3.Thm_GlobalTheory_Port_formsLev_re
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_16.hex_92.Thm_GlobalTheory_Published_HeckeLAdicCharacter_full
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.ChartsLv GlobalTheory.Mem.Top.KerOne.CertEq
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.KerOne GlobalTheory.Mem.Top.KerOne.CertEq GlobalTheory.Mem.Top.KerOne.CertEq.TopStep
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.MainNotions.G.CmpJ.PStabEq Matrix
open scoped TensorProduct
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.Top.KerOne.CertEq.TopStep
theorem _root_.solution : ∀ {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} (w : ColW B f T), K.Over B.toPre → Forced K B T → Pinned K B f T w →
    ∀ (Z : w.Lt) (t : ColumnDataSplitPrimes K w Z) (Wt : Set B.places.Pl) (nch : NChoice (w.D Z)) (_ : NchT w Z Wt nch) (Y : DivX (w.D Z)),
    V4.MuIsW (w.st Z) f T Wt w.I.xi → TC.QpIs w.I Y.Qp →
    ∀ (O : ∀ u a, GL3Theta.LiftObj (w.D Z) ((w.D Z).chTw u a)), TC.StdO w.I w.l Z Y.Qp O →
    (∀ u a i, i < B.R.m → Formalism.L2.Ker.UnfIsAll (O u a) i) → ∀ (E : KerEnt (w.D Z) Y (w.tw Z)), TC.EntOk E O →
    ∀ u (v : (w.D Z).what₂.places.Pl) (hg : GIdx (w.D Z).host ((w.D Z).mem u).A.T ((w.D Z).what₂.places.resChar v)),
      haveI : Fact ((w.D Z).what₂.places.resChar v).Prime := ⟨(w.D Z).what₂.places.resChar_prime v⟩
      ∀ (i : ℕ) (hi : i + 1 ≤ (w.D Z).R.m), i + 1 = (w.D Z).R.m →
      ∃ (Fo : FormsIn ((w.D Z).fm u) (i + 1) hi) (_ : Finite Fo.Ch) (S : StepD t.g.herm u v hg Fo),
        StepTiesD t.g.herm u v hg hi Fo S t.cmp := by
  intro K B f T w hO hF hP Z t Wt nch n Y hmu hQp O hO' hunf E hE u v hg
  intro i hi h
  let F := t.C.forms u
  let dt := GlobalTheory.Port.detTieOf t.full.1.base (F.cls (i+1) hi (Or.inr h)).lev
  let Fo : FormsIn ((w.D Z).fm u) (i + 1) hi := GlobalTheory.Port.formsInOne (F.val (i+1) hi (Or.inr h)) dt
  let dtM : GlobalTheory.Port.MemDt F := ⟨fun j hj h' => GlobalTheory.Port.detTieOf t.full.1.base _, fun j h1 h2 β => GlobalTheory.Port.detTieOf t.full.1.base _⟩
  have hL0 := GlobalTheory.Port.base_lattice_self_dual_of_chain t.C u dtM i hi v hg
  rw [GlobalTheory.Port.formsInMem_top F dtM i hi h] at hL0
  have hL : GlobalTheory.Port.ChartBaseLatticeEqSelfDualAtP u Fo ((w.D Z).what₂.places.resChar v) := hL0
  obtain ⟨Cm, h1, h2, -⟩ := (F.val (i+1) hi (Or.inr h)).de
  obtain ⟨B0, hstd, hB⟩ := GlobalTheory.Port.baseEx_of t.g.herm u v hg Fo Cm h1 h2 hL
  haveI : IsFractionRing ((w.D Z).gat u v hg).O ((w.D Z).gat u v hg).Kf :=
    (((w.D Z).gat u v hg).P.setting (plc t.Gt u v hg)).frac_O
  have hfin := GlobalTheory.Port.chi_fin_top F (i + 1) hi h
  have hrat : Formalism.L2.G.Cmp.ChiRatAll (F.cls (i+1) hi (Or.inr h)).lev (w.D Z).what₂.embLL := by
    obtain ⟨k, hR⟩ := (t.std u).ends (i+1) hi (Or.inr h)
    exact GlobalTheory.ChiRatStd.chiRatAll_of_reads w.I w.ok w.pins w.l Z u w.I.mu0 (i+1) hi (badG (w.D Z)) (fun _ => ())
      _ rfl (fun β => Formalism.MainNotions.G.CmpJ.oneChart (F.cls (i+1) hi (Or.inr h)) β) k hR (fun _ => hfin) ()
  obtain ⟨ψ, hψ⟩ := GlobalTheory.Mem.Top.KerTwPsi.exists_psiTiedJ hi (F.cls (i+1) hi (Or.inr h)).lev
    (Formalism.MainNotions.G.ChartsLv.sameU_of Fo ()) (t.cmp.embW u v hg) hrat hfin
  let S : StepD t.g.herm u v hg Fo :=
    { B := B0
      B_lat := fun _ => hB ()
      ψ := fun _ => ψ
      fin := fun β => GlobalTheory.Port.fin_of Fo β _ }
  have hT : ¬ (w.D Z).what₂.places.resChar v ∣ Fo.T := hg.2.2.2.2.2
  refine ⟨Fo, (inferInstance : Finite Unit), S, ?_, ?_, ?_, hstd, fun _ => hψ, ?_, trivial, hT⟩
  · intro β w' hw x hx hx1 hx2
    exact (GlobalTheory.Port.formsLev_re (rankN (w.D Z) (i + 1) hi) (w.D Z).sp.cm.sig ((w.D Z).sp.X (i + 1)).gram (gramN (w.D Z) (i + 1) hi)
      (gramN_apply (w.D Z) (i + 1) hi) (Fo.K β).lev w').2.2 (fun hb => Formalism.L2.G.bad_notOver u v hg w' hb hw)
      (GlobalTheory.Port.T_not_mem hg.1 hT w' hw) ((stab_frB Fo S β w' hw hT x hx).2 ⟨hx1, hx2⟩)
  · intro β w' hw x hx
    have hle := (GlobalTheory.Port.formsLev_re (rankN (w.D Z) (i + 1) hi) (w.D Z).sp.cm.sig ((w.D Z).sp.X (i + 1)).gram (gramN (w.D Z) (i + 1) hi)
      (gramN_apply (w.D Z) (i + 1) hi) (Fo.K β).lev w').1 hx
    exact (stab_frB Fo S β w' hw hT x hle.1).1 hle
  · exact Formalism.L2.G.bad_notOver u v hg
  · intro β cl
    exact GlobalTheory.Port.chRat_ofChiD (GlobalTheory.Mem.ChiDVal.chiD_values_and_cc_top B f T w Z).1 _ _ _
end GlobalTheory.Mem.Top.KerOne.CertEq.TopStep
