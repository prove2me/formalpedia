-- Prove2me | solution 1 for GlobalTheory.SlopeEigen.degLB_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:16:23.957909+00:00
-- url     : https://prove2.me/submissions/9cfd09b3-5388-48eb-b8d8-4d5973072796

import Mathlib
import Definitions.hex_c6.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FrobeniusTwistEigen
import Definitions.hex_71.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfScaledAlongPerm
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_be.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrincipalIdealRingStalk
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_14.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneSubbundleSplitAtPoints
import Definitions.hex_1a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeAndEigenDegrees
import Theorems.hex_17.hex_2f.Thm_GlobalTheory_SlopeEigen_isVB_of_mono
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_ba.hex_fa.Thm_GlobalTheory_IsArithVar_isNoetherian
import Theorems.hex_6f.hex_9d.Thm_GlobalTheory_VBExt_isVB_and_cls_det_of_shortExact
import Theorems.hex_51.hex_4f.Thm_GlobalTheory_VB_IsFrame_cls_det_eq_zero
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_VB_IsFrame_map_iso
import Theorems.hex_7f.hex_6a.Thm_GlobalTheory_VB_IsProjCurve_deg_cokernel
import Theorems.hex_82.hex_71.Thm_GlobalTheory_VB_IsProjCurve_isNoetherian
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_VB_IsProperCurve_isNoetherian
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_0c.hex_b6.Thm_GlobalTheory_VB_deg_eq_zero_of_isZero
import Theorems.hex_bb.hex_61.Thm_GlobalTheory_VB_exists_line_subsheaf_split_at_finite
import Theorems.hex_f6.hex_0a.Thm_GlobalTheory_VB_genRank_cokernel
import Theorems.hex_ff.hex_cf.Thm_GlobalTheory_VB_genRank_sat
import Theorems.hex_be.hex_dc.Thm_GlobalTheory_VB_isFrame_freeFrame
import Theorems.hex_c0.hex_9e.Thm_GlobalTheory_VB_isVB_freeModule_fin
import Theorems.hex_9b.hex_21.Thm_GlobalTheory_VB_isVB_zero_iff
import Theorems.hex_5b.hex_80.Thm_P2M_GlobalTheory_VB_isVB_of_isTorsionFree_and_isSubbundle_sat__55a2c806041e
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero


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
theorem _root_.solution [Infinite k] (hC : IsSmoothProjCurve k C) (r : ℕ) :
    ∀ {E : C.Modules}, IsVB E r → degLB k (det E r) = deg k E := by
  have hP := hC.toIsProjCurve
  have := hP.isNoetherian
  induction r with
  | zero =>
    intro E hE
    have he : IsFrame (F := E) (U := ⊤) (Fin.elim0 : Fin 0 → Γ(E, ⊤)) := by
      have φ : QCoh.freeModule C (Fin 0) ≅ E :=
        (isVB_zero_iff.1 (isVB_freeModule_fin C 0)).iso (isVB_zero_iff.1 hE)
      have := (isFrame_freeFrame C (Fin 0)).map_iso φ.hom
      convert this using 1
    rw [deg_eq_zero_of_isZero k (isVB_zero_iff.1 hE), ← hP.degPic_cls hE.isLB_det,
      he.cls_det_eq_zero, map_zero]
  | succ r ih =>
    intro E hE
    have := hE.isFiniteQC
    obtain ⟨G, φ, hG, _, -⟩ :=
      exists_line_subsheaf_split_at_finite k C hP.isProjOver E r hE ∅ Set.finite_empty
    have h₁ : IsVB (sat φ) 1 := by
      have := isVB_of_mono hC hE (satι φ)
      rwa [genRank_sat, hG.genRank_eq] at this
    obtain ⟨s, h₃⟩ := ((isVB_of_isTorsionFree_and_isSubbundle_satι k C hC).2 E G φ).isVB_cokernel
    obtain rfl : s = r := by
      have := genRank_cokernel (satι φ)
      rw [hE.genRank_eq, h₁.genRank_eq, h₃.genRank_eq] at this
      omega
    have hS : (ShortComplex.mk _ (cokernel.π (satι φ)) (cokernel.condition _)).ShortExact :=
      { exact := ShortComplex.exact_cokernel _ }
    obtain ⟨h₂, e⟩ := VBExt.isVB_and_cls_det_of_shortExact C _ 1 s hS h₁ h₃
    have e' := hP.degLB_of_cls_eq_add _ _ _ e
    have e'' := hP.deg_cokernel (satι φ)
    rw [add_comm s 1]
    change degLB k (det E (1 + s)) = degLB k (det (sat φ) 1) + degLB k (det (cokernel (satι φ)) s)
      at e'
    rw [e', h₁.degLB_det_one, ih h₃, e'']
    ring
end GlobalTheory.SlopeEigen
