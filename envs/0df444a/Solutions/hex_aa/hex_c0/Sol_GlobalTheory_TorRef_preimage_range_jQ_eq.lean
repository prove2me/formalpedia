-- Prove2me | solution 1 for GlobalTheory.TorRef.preimage_range_jQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:42:04.118346+00:00
-- url     : https://prove2.me/submissions/4b13b5cb-99ef-42cb-90a1-c8257764f4e2

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_18.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPreimageEqRange
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9f.hex_75.Thm_GlobalTheory_IsAffineQuotient_isOpenMap
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (X : Model Xo c β) (Y : Model Xo c (RingHom.id c.F))
    (ρ : gen Y ⟶ gen X), Y.jQ ≫ ρ = X.jQ → ρ ⁻¹' Set.range X.jQ = Set.range Y.jQ := by
  intro E _ _ _ H D l Xo c O _ β X Y ρ hρ

  have hsY : IsSeparated Y.s := by
    obtain ⟨N, i, hi, hs⟩ := Y.proj
    have : IsProper (PSpace.str c.F N) := isProper_str _ N
    rw [← hs]; infer_instance
  have hsep : IsSeparated (terminal.from (gen Y)) := by
    have : terminal.from (gen Y) = pullback.snd Y.s (spMap (RingHom.id c.F)) ≫ terminal.from _ :=
      terminal.hom_ext _ _
    rw [this]; infer_instance
  have hρsep : IsSeparated ρ := by
    have : ρ ≫ terminal.from (gen X) = terminal.from (gen Y) := terminal.hom_ext _ _
    haveI : IsSeparated (ρ ≫ terminal.from (gen X)) := by rw [this]; exact hsep
    exact IsSeparated.of_comp ρ (terminal.from (gen X))
  haveI := X.jQ_open
  haveI := Y.jQ_open
  let V : (gen Y).Opens := ρ ⁻¹ᵁ X.jQ.opensRange
  have hV : (V : Set (gen Y)) = ρ ⁻¹' Set.range X.jQ := rfl
  have hAV : Set.range Y.jQ ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι, hV]
    rintro _ ⟨z, rfl⟩
    exact ⟨z, by rw [← hρ]; rfl⟩
  let s : Xo.XF c ⟶ V.toScheme := IsOpenImmersion.lift V.ι Y.jQ hAV
  have hs : s ≫ V.ι = Y.jQ := IsOpenImmersion.lift_fac _ _ _
  have hBV : Set.range (V.ι ≫ ρ) ⊆ Set.range X.jQ := by
    rintro _ ⟨w, rfl⟩
    have hw : V.ι w ∈ (V : Set (gen Y)) := by rw [← Scheme.Opens.range_ι]; exact ⟨w, rfl⟩
    rw [hV] at hw
    exact hw
  let r : V.toScheme ⟶ Xo.XF c := IsOpenImmersion.lift X.jQ (V.ι ≫ ρ) hBV
  have hr : r ≫ X.jQ = V.ι ≫ ρ := IsOpenImmersion.lift_fac _ _ _
  have hsr : s ≫ r = 𝟙 _ := by
    rw [← cancel_mono X.jQ, Category.assoc, hr, ← Category.assoc, hs, hρ, Category.id_comp]
  haveI : IsSeparated (r ≫ X.jQ) := by rw [hr]; infer_instance
  haveI : IsSeparated r := IsSeparated.of_comp r X.jQ
  haveI : IsClosedImmersion (s ≫ r) := by rw [hsr]; infer_instance
  haveI : IsClosedImmersion s := IsClosedImmersion.of_comp s r
  have hcl : IsClosed (Set.range s) := s.isClosedEmbedding.isClosed_range
  have hpre : V.ι ⁻¹' Set.range Y.jQ = Set.range s := by
    ext x; constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, V.ι.isOpenEmbedding.injective ?_⟩
      rw [← hz, ← hs]; rfl
    · rintro ⟨z, rfl⟩; exact ⟨z, by rw [← hs]; rfl⟩
  have hd : Dense (Set.range s) := by
    rw [← hpre]; exact Y.jQ_dense.preimage V.ι.isOpenEmbedding.isOpenMap
  apply Set.Subset.antisymm
  · intro v hv
    obtain ⟨w, rfl⟩ : v ∈ Set.range V.ι := by rw [Scheme.Opens.range_ι, hV]; exact hv
    have hw : w ∈ Set.range s := by
      rw [← hcl.closure_eq, hd.closure_eq]; trivial
    rw [← hpre] at hw
    exact hw
  · exact hAV.trans (by rw [Scheme.Opens.range_ι, hV])
end GlobalTheory.TorRef
