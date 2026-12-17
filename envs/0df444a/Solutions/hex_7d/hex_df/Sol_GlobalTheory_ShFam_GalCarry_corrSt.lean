-- Prove2me | solution 1 for GlobalTheory.ShFam.GalCarry.corrSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:28:06.971481+00:00
-- url     : https://prove2.me/submissions/f0baa6ca-aef9-400e-8157-a8c8cd721bbc

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_53.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Side
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfBijectiveGeomPointsSmoothProjCharZero
import Definitions.hex_ea.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SideGenericPointLiftStatement
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SideGenericPointRelationStatement
import Definitions.hex_ce.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuativeLiftUniqueClosedPointStatement
import Definitions.hex_9a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendGenericPointMorphismOfStalksStatement
import Definitions.hex_64.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointRelationOfMorphismStatement
import Definitions.hex_29.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CorrespondenceStatement
import Theorems.hex_84.hex_2a.Thm_GlobalTheory_ShFam_GalCarry_Corr_side_exists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_09.hex_49.Thm_GlobalTheory_BijPointsIso_isIso_of_bijective_points
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
open GlobalTheory.ShFam.GalCarry.Corr
namespace GlobalTheory.ShFam.GalCarry
theorem _root_.solution : CorrSt := by
  intro F _ _ I I' Y Y' Rel hs hb hu hu' hv
  have h1 : Side Y Y' Rel := ⟨hs, hb, hu, hv⟩
  have h2 : Side Y' Y (fun (K : Type) [Field K] i' i p' p => Rel K i i' p p') :=
    ⟨fun K _ i' i p' p h => (hs K i i' p p' h).symm, fun K K' _ _ ν i' i p' p h => hb K K' ν i i' p p' h,
      fun K _ _ i' p' => hu' K i' p',
      fun V _ _ _ L _ ν k _ r i' i q' q hν hr h => hv V L ν k r i i' q q' hν hr h⟩
  choose f φ hφs hφ using side_exists Rel h1
  choose g ψ hψs hψ using side_exists _ h2
  have gf : ∀ i, g (f i) = i := by
    intro i
    let p : Sp (AlgebraicClosure (Y i).Fn) ⟶ (Y i).X :=
      spMap (algebraMap (Y i).Fn (AlgebraicClosure (Y i).Fn)) ≫ genericPt (Y i)
    obtain ⟨_, _, huq⟩ := hu' _ (f i) (p ≫ φ i)
    have e := (huq ⟨i, p⟩ (hφ i _ p)).trans (huq ⟨g (f i), _⟩ (hψ (f i) _ (p ≫ φ i))).symm
    exact (congrArg Sigma.fst e).symm
  have fg : ∀ i', f (g i') = i' := by
    intro i'
    let p' : Sp (AlgebraicClosure (Y' i').Fn) ⟶ (Y' i').X :=
      spMap (algebraMap (Y' i').Fn (AlgebraicClosure (Y' i').Fn)) ≫ genericPt (Y' i')
    obtain ⟨_, _, huq⟩ := hu _ (g i') (p' ≫ ψ i')
    have e := (huq ⟨f (g i'), _⟩ (hφ (g i') _ (p' ≫ ψ i'))).trans (huq ⟨i', p'⟩ (hψ i' _ p')).symm
    exact congrArg Sigma.fst e
  refine ⟨⟨f, g, gf, fg⟩, fun i => ?_⟩
  have hbij : ∀ (K : Type) [Field K] [IsAlgClosed K],
      Function.Bijective (fun p : Sp K ⟶ (Y i).X => p ≫ φ i) := by
    intro K _ _
    refine ⟨fun p₁ p₂ (e : p₁ ≫ φ i = p₂ ≫ φ i) => ?_, fun p' => ?_⟩
    · obtain ⟨_, _, huq⟩ := hu' K (f i) (p₁ ≫ φ i)
      have r2 := hφ i K p₂
      rw [← e] at r2
      have e' := (huq ⟨i, p₁⟩ (hφ i K p₁)).trans (huq ⟨i, p₂⟩ r2).symm
      exact eq_of_heq (Sigma.mk.inj_iff.1 e').2
    · obtain ⟨⟨j, p⟩, hr, -⟩ := hu' K (f i) p'
      obtain ⟨_, _, huq⟩ := hu K j p
      have e' := (huq ⟨f i, p'⟩ hr).trans (huq ⟨f j, p ≫ φ j⟩ (hφ j K p)).symm
      have hij : j = i := by
        have := congrArg g (congrArg Sigma.fst e')
        rw [gf, gf] at this
        exact this.symm
      subst hij
      exact ⟨p, (eq_of_heq (Sigma.mk.inj_iff.1 e').2).symm⟩
  have := GlobalTheory.BijPointsIso.isIso_of_bijective_points F (Y i) (Y' (f i)) (φ i) (hφs i) hbij
  exact ⟨asIso (φ i), fun K _ _ p => hφ i K p⟩
end GlobalTheory.ShFam.GalCarry
