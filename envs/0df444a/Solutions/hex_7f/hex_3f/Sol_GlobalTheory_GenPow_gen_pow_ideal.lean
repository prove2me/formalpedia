-- Prove2me | solution 1 for GlobalTheory.GenPow.gen_pow_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:26.732071+00:00
-- url     : https://prove2.me/submissions/1ee211c9-82e8-458c-9089-f4acafdfd0a1

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_62.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetBundleInvertibleSectionsLocalStatement
import Definitions.hex_f6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFunctionCuttingDivisorStatement
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenPowIdeal
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5b.hex_28.Thm_GlobalTheory_AffineCover_exists_cover
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_Algebraise_exists_cover
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_AmpleSpread_exists_cover
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d9.hex_a0.Thm_GlobalTheory_GenericKTriv_exists_cover
import Theorems.hex_5c.hex_73.Thm_GlobalTheory_IsAmpleLB_exists_affine_le
import Theorems.hex_6b.hex_da.Thm_GlobalTheory_IsAmpleLB_exists_cover
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_fc.hex_42.Thm_GlobalTheory_LevelQuotRep_exists_cover
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_47.hex_61.Thm_GlobalTheory_PolFin_isLB_detLie_of_polOf
import Theorems.hex_bd.hex_e1.Thm_GlobalTheory_ProductAcyclic_exists_cover
import Theorems.hex_e6.hex_f3.Thm_GlobalTheory_RaisedAmple_exists_cover
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_d6.hex_41.Thm_GlobalTheory_Retract_exists_affine_le
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_6f.hex_3e.Thm_GlobalTheory_SectionsProduct_exists_affine_le
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_09.hex_8a.Thm_GlobalTheory_T_det_bundle_invertible_sections_local
import Theorems.hex_44.hex_aa.Thm_GlobalTheory_T_exists_function_cutting_divisor
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_36.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_cover
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.GenPow
namespace GlobalTheory.GenPow
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) (X : GMod Xo c) (Y : Model Xo c (RingHom.id c.F)) (BY : GlobalTheory.EffCartierData Y.X) (k : ℕ) (ρ : gen Y ⟶ gen X),
    Y.jQ ≫ ρ = X.jQ → GlobalTheory.IsAmpleLB (polOf Y k BY) →
    ∃ n : ℕ, 0 < n ∧ ∀ y : gen Y, ∃ (U : (gen X).affineOpens) (B : (gen Y).affineOpens) (hB : B.1 ≤ ρ ⁻¹ᵁ U.1)
      (T : Set Γ(gen Y, ρ ⁻¹ᵁ U.1)), y ∈ B.1 ∧
      (∀ t ∈ T, ∀ (A : (gen Y).affineOpens) (hA : A.1 ≤ ρ ⁻¹ᵁ U.1),
        resG (gen Y) hA t ∈ ((BY.idealSheaf ^ n).comap (genι Y)).ideal A) ∧
      ((BY.idealSheaf ^ n).comap (genι Y)).ideal B = Ideal.span (resG (gen Y) hB '' T) := by
  intro E _ _ _ H D l Xo c X Y BY k ρ hρ hY
  have hM : (GlobalTheory.FlagMod.detOm Y).IsLB := GlobalTheory.CechPic.isLB_dual (GlobalTheory.PolFin.isLB_detLie_of_polOf hY.isLB)
  obtain ⟨N, hN, K, s, hs, -⟩ := hY.exists_cover
  refine ⟨N, hN, fun y => ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hs.ge (Set.mem_univ (genι Y y)))
  obtain ⟨U, hU, e, he, heu⟩ := GlobalTheory.T.det_bundle_invertible_sections_local E H D l Xo c X Y ρ hρ hM y
  obtain ⟨t, ht₁, ht₂⟩ := GlobalTheory.T.exists_function_cutting_divisor (genι Y) (GlobalTheory.FlagMod.detOm Y) BY k N (s i) (ρ ⁻¹ᵁ U.1) e hM he heu
  obtain ⟨B, hyB, hB'⟩ := GlobalTheory.EffCartierData.exists_affine_le
    (V := ρ ⁻¹ᵁ U.1 ⊓ genι Y ⁻¹ᵁ nonzeroLocus (s i)) (x := y) ⟨hU, hi⟩
  refine ⟨U, B, hB'.trans inf_le_left, {t}, hyB, ?_, ?_⟩
  · rintro t' rfl A hA'
    exact ht₁ A hA'
  · rw [Set.image_singleton]
    exact ht₂ B _ (hB'.trans inf_le_right)
end GlobalTheory.GenPow
