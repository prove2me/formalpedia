-- Prove2me | solution 1 for GlobalTheory.HTSheaf.ptsEquiv_levPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:51:00.547567+00:00
-- url     : https://prove2.me/submissions/0699247a-ef76-44df-acfd-1cf358b4e867

import Mathlib
import Definitions.hex_81.hex_49.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SplitMapEqZeroOfMemAnn
import Definitions.hex_45.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FibLatPreSubSpanSubLe
import Theorems.hex_ca.hex_51.Thm_P2M_GlobalTheory_HTSheaf_levPt___5d1fa8f86a30
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e1.hex_ea.Thm_GlobalTheory_ComplexPoints_top_le_preimage_iff
import Theorems.hex_4f.hex_46.Thm_GlobalTheory_CoordAdd_toUnit_left
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a9.hex_6d.Thm_GlobalTheory_PtNorm_isLocalRing_intO
import Theorems.hex_71.hex_77.Thm_GlobalTheory_PtNorm_top_le_preimage_iff
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_TangentOrigin_top_le_preimage_iff
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_93.hex_3d.Thm_GlobalTheory_ZH_LabelKernel_toUnit_left
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct NNReal CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.HTLat GlobalTheory.LocM GlobalTheory.ChTor
open GlobalTheory.PtNorm (evz top_le_preimage_iff isLocalRing_intO)
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTSheaf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {p : ℕ} {C : SCF p}
  (P : PointsOfFlagModel.PtC Y C)
namespace GlobalTheory.HTSheaf
theorem _root_.solution (k : ℕ) (a : Dw.La) : ptsEquiv P (levPt P k a) = (toUnit _ ≫ Y.oF.etaA a) ^ (l.A / k) := by
  rw [← MonObj.comp_pow]
  refine Over.OverMorphism.ext ((levPt_ι P k a).trans ?_)
  rw [Over.comp_left, Over.toUnit_left]
  exact congrArg (· ≫ _) (Category.id_comp _).symm
end GlobalTheory.HTSheaf
