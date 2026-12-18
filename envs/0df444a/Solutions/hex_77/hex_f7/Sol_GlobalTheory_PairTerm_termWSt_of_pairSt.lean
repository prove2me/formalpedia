-- Prove2me | solution 1 for GlobalTheory.PairTerm.termWSt_of_pairSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T07:26:37.903898+00:00
-- url     : https://prove2.me/submissions/79c1b275-28a2-4422-a933-1e77fe463d6f

import Mathlib
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_ac.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairStatementOfHeightAlterationStatement
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TerminalChainOfHyp
import Theorems.hex_66.hex_e8.Thm_GlobalTheory_PairTerm_arMix_dCh
import Theorems.hex_65.hex_48.Thm_GlobalTheory_PairTerm_whole_ext
import Theorems.hex_7b.hex_59.Thm_GlobalTheory_PairTerm_lnSym_rootLn
import Theorems.hex_ee.hex_c6.Thm_GlobalTheory_PairTerm_lnSym_wholeLn
import Theorems.hex_54.hex_df.Thm_GlobalTheory_PairTerm_lnLB_rootLn
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_0d.hex_e0.Thm_Formalism_L2_Geo_wtL_sum
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_3e.hex_2d.Thm_GlobalTheory_PairTerm_lnLB_false
import Theorems.hex_9f.hex_e4.Thm_GlobalTheory_PairTerm_lnLB_true
import Theorems.hex_e1.hex_ad.Thm_GlobalTheory_PairTerm_vdiv_lnId_false
import Theorems.hex_42.hex_4d.Thm_GlobalTheory_PairTerm_vdiv_lnId_true
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d3.hex_46.Thm_GlobalTheory_ShFam_Pad_AdmTest_exists_placeW_nonunit
import Theorems.hex_fb.hex_f3.Thm_GlobalTheory_ShFam_Pad_AdmTest_placeW_spec
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_18.hex_17.Thm_GlobalTheory_ShFam_Pad_admEx
import Theorems.hex_49.hex_77.Thm_GlobalTheory_ShFam_Pad_mdlOf_lieW
import Theorems.hex_fe.hex_c8.Thm_GlobalTheory_ShFam_Pad_mdlOf_omW_Dv
import Theorems.hex_cb.hex_20.Thm_GlobalTheory_ShFam_Pad_placeW_spec
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairTerm
namespace GlobalTheory.PairTerm
theorem _root_.solution (hP : PairSt) : TermWSt := by
  intro D O hO p _
  classical
  choose jc hjc hnu using fun la : Formalism.L2.Geo.PlL D p => AdmTest.exists_placeW_nonunit D p la
  choose z _ using fun la => admEx O.S O.κ p Fact.out (placeW D p la (jc la)) (hnu la) 3 (one_add_lt_three Fact.out)
  letI := Formalism.L2.Geo.finPl D p
  refine ⟨Formalism.L2.Geo.PlL D p, Formalism.L2.Geo.finPl D p, Formalism.L2.Geo.wtL D p, fun la => placeW D p la (jc la), hnu, jc, z,
    fun la => (AdmTest.placeW_spec (hjc la)).2, Formalism.L2.Geo.wtL_sum D p, ?_⟩
  intro Sx R hR k m hk hm G hG
  have key := whole_ext (fun la => mdlOf (z la) (jc la)) (fun la => rootOf (z la) (jc la))
    (A := Sym D.host.E →₀ ℤ) (arIn O.s O.Φ O.met.hm).num
    (fun x : Bool × Ln O.S.Dw => lnSym (Function.update (ArIn.ind Sx) p x.1) (some R) x.2) (dimFl D.what₂.Tau O.N)
    (rootLn O.S) (wholeLn O.S) (fun la x => (lnLB (z la) x.1 x.2).c1)
    (fun la l => vdiv Fact.out (hnu la) _ _ _ (lnId (z la) Fact.out (hnu la) l)) (Real.log p) (Formalism.L2.Geo.wtL D p)
    (hP D O hO p _ hnu (fun la => (AdmTest.placeW_spec (hjc la)).1) z Sx R hR)
    (fun la b x => congrArg FinLB.c1 (lnLB_rootLn (z la) (jc la) b x))
    (fun la i => ⟨congrArg FinLB.c1 ((lnLB_false _ _ _).trans (mdlOf_lieW (z la) (jc la) i).1.symm),
      congrArg FinLB.c1 ((lnLB_false _ _ _).trans (mdlOf_lieW (z la) (jc la) i).2.symm),
      vdiv_lnId_false (z la) _ _ _ _ (letterOf_whole O.S i)⟩)
    (fun la i => ⟨congrArg FinLB.c1 ((lnLB_true _ _ _).trans (mdlOf_omW (z la) (jc la) i).1.symm),
      congrArg FinLB.c1 ((lnLB_true _ _ _).trans (mdlOf_omW (z la) (jc la) i).2.symm),
      (vdiv_lnId_true (z la) _ _ _ _ (letterOf_whole O.S i.rev)).trans (mdlOf_omW_Dv (z la) (jc la) i).symm⟩)
    k m hk hm G hG
  refine Eq.trans ?_ key
  exact arMix_dCh (arIn O.s O.Φ O.met.hm) Sx R p
    (fun _ (x : Bool × Ln O.S.Dw) => lnSym (Function.update (ArIn.ind Sx) p x.1) (some R) x.2) (rootLn O.S) (wholeLn O.S)
    (fun _ b x => lnSym_rootLn O.S _ _ x) (fun _ b l => lnSym_wholeLn O.S _ _ l) k G
end GlobalTheory.PairTerm
