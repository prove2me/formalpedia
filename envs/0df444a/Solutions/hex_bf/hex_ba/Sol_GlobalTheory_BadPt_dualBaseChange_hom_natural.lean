-- Prove2me | solution 1 for GlobalTheory.BadPt.dualBaseChange_hom_natural
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:03:09.527156+00:00
-- url     : https://prove2.me/submissions/2433ad8c-0db6-4a17-bbb3-ca49ed5cfa1d

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_66.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleEndomorphismCommuteExtension
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_4a.hex_ee.Thm_GlobalTheory_CartierDual_baseChange_map
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_c5.hex_d0.Thm_GlobalTheory_baseChange_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt
namespace GlobalTheory.BadPt
theorem _root_.solution (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (K : Type) [Field K] [Algebra R K]
    (Γ' : PDivGroup p R) (g' : Γ' ⟶ Γ') :
    dualHom _ _ (PDivGroup.baseChangeMap K g') ≫ (PerfdLat.dualBaseChange K Γ').hom =
      (PerfdLat.dualBaseChange K Γ').hom ≫ PDivGroup.baseChangeMap K (dualHom _ _ g') := by
  exact PDivGroup.hom_ext fun n => BialgHom.ext fun x => (CartierDual.baseChange_map K (g'.app n) x).symm
end GlobalTheory.BadPt
