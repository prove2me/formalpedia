-- Prove2me | solution 1 for GlobalTheory.SlopeEigen.deg_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:49.755355+00:00
-- url     : https://prove2.me/submissions/60bfa21f-2906-4321-a139-21b332d1d65c

import Mathlib
import Definitions.hex_c6.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FrobeniusTwistEigen
import Definitions.hex_71.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfScaledAlongPerm
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_be.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrincipalIdealRingStalk
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_14.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneSubbundleSplitAtPoints
import Definitions.hex_1a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeAndEigenDegrees
import Theorems.hex_a4.hex_6e.Thm_GlobalTheory_SlopeEigen_degLB_det
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_04.hex_c0.Thm_GlobalTheory_CechPic_cls_dual
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_13.hex_53.Thm_GlobalTheory_VB_IsVB_lbIso_det_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistEigen
open GlobalTheory.QCoh (IsFiniteQC stalkLinear)
open GlobalTheory GlobalTheory.SlopeEigen
variable {k : Type} [Field k] {C : Scheme.{0}} [Algebra k Γ(C, ⊤)] [IsIntegral C]
namespace GlobalTheory.SlopeEigen
theorem _root_.solution [Infinite k] (hC : IsSmoothProjCurve k C) {E : C.Modules} {r : ℕ}
    (h : IsVB E r) : deg k (dual E) = -deg k E := by
  have hP := hC.toIsProjCurve
  rw [← degLB_det hC r h, ← degLB_det hC r h.dual, ← hP.degPic_cls h.isLB_det, ← map_neg,
    ← CechPic.cls_dual h.isLB_det (CechPic.isLB_dual h.isLB_det), hP.degPic_cls]
  exact (degLB_congr (CechPic.isLB_dual h.isLB_det) h.dual.isLB_det h.lbIso_det_dual).symm
end GlobalTheory.SlopeEigen
