-- Prove2me | solution 1 for GlobalTheory.MBLow.TanRed.levels_of_tanRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:18:12.887903+00:00
-- url     : https://prove2.me/submissions/721d1c0d-4cf0-4b24-bdad-cfc408ee9d15

import Mathlib
import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_a7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigValD
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusExtensionPointOfIntegralModelPoint
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_db.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelTangentVectorTorusPointReducesToOrigin
import Theorems.hex_fa.hex_46.Thm_GlobalTheory_MBLow_TanRed_redE_dualMap
import Theorems.hex_33.hex_c6.Thm_GlobalTheory_MBLow_TanRed_red_lift_eq_eSec
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_8e.hex_e5.Thm_GlobalTheory_Cris_SqExt_val_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_e4.hex_9f.Thm_GlobalTheory_HolGen_val_pull
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f3.hex_e5.Thm_GlobalTheory_Vanishing_H0_val_pull
import Theorems.hex_5f.hex_b5.Thm_GlobalTheory_WeilExp_val_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.TanRed
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}
  {D : DegData R I} {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.MBLow.TanRed
theorem _root_.solution (U : UnifPre I D A G) (y : epsR R ⟶ G) (hy : IsTangent y) (gm : GtPt D.toPre (epsR R))
    (h : TanRel U y gm) (e : ℕ) :
    eSec (thickObj R I e G) ≫ (U.gt e).pG.left = (thick R I e ≫ redE R) ≫ gm.b.left ∧
    ∀ χ (z : Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) C, Good D.toPre.P.L z C →
      val ((U.gt e).t χ) (eSec (thickObj R I e G)) z C = val (gm.s χ) (thick R I e ≫ redE R) z C := by
  obtain ⟨ye, h1, h2, h3⟩ := h e
  have hr := red_lift_eq_eSec y hy e ye h1
  refine ⟨?_, fun χ z C hC => ?_⟩
  · rw [← hr, Category.assoc, h2, ← Category.assoc, redE_dualMap]
  · rw [← hr, ← redE_dualMap]
    exact (val_pull hC _ _ _).symm.trans ((val_corr hC (h3 χ) _).trans (val_pull hC _ _ _))
end GlobalTheory.MBLow.TanRed
