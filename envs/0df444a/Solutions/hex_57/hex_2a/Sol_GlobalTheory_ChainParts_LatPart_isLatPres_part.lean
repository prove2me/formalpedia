-- Prove2me | solution 1 for GlobalTheory.ChainParts.LatPart.isLatPres_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T01:21:44.096185+00:00
-- url     : https://prove2.me/submissions/fba6ed4a-bd1c-4edb-a3e8-869e3a00416f

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_d1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameLocal
import Definitions.hex_21.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCovering
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalModelBasisEmbeddingDecomp
import Theorems.hex_2e.hex_a9.Thm_GlobalTheory_ChainParts_LatPart_eA_idem
import Theorems.hex_63.hex_f2.Thm_GlobalTheory_ChainParts_LatPart_rank_eq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9c.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndBCNab_hid
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_6b.hex_1e.Thm_GlobalTheory_ChainPts_SummandLat_isLat_summand
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1e.hex_0b.Thm_P2M_GlobalTheory_HodgeTateImage_lift___a6b2a1cebbed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ChainParts GlobalTheory.ChainParts.LatPart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.ChainParts.LatPart
theorem _root_.solution (Z : LocM.Mdl Y i₀) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {B : Vert.Model O} {h : B.X ⟶ Z.X} {a₀ : Fin Z.m} (ha : ((h ⁻¹ᵁ (Z.U a₀).1 : B.X.Opens) : Set B.X).Nonempty)
    {Λ : Type} [CommRing Λ] (P : EPres B Λ) {m m' : ℕ} (hr : P.r = m) {x : Fin m → Letter Dw} {d : Bool}
    (s : ∀ a : Fin Z.m, Fin m → Γ(P.E'.V, h ⁻¹ᵁ (Z.U a).1)) (h₁ : IsLat Z h x d d P.E'.V s)
    (h₂ : IsLat Z h x d (!d) P.E.V fun a i => P.ψ.hom.app _ (s a i)) {n : ℕ} (c : Fin n → Γ(B.X, ⊤)) (b : Fin n → Λ)
    (σ : Fin m' → Fin m) (hσ : Function.Injective σ) (hin : ∀ a k, (eA P.E' c b).app _ (s a (σ k)) = s a (σ k))
    (hout : ∀ a i, i ∉ Set.range σ → (eA P.E' c b).app _ (s a i) = 0) (r : ℕ) vb vb' iso :
    IsLatPres Z h (fun k => x (σ k)) d ⟨r, (partF c b).obj P.E, (partF c b).obj P.E', vb, vb', (partF c b).map P.ψ, iso⟩ := by
  have key (M : AM B Λ) (hM : GlobalTheory.VB.IsVB M.V m) (t : ∀ a : Fin Z.m, Fin m → Γ(M.V, h ⁻¹ᵁ (Z.U a).1)) (d' : Bool)
      (ht : IsLat Z h x d d' M.V t) (k₁ : ∀ a k, (eA M c b).app _ (t a (σ k)) = t a (σ k))
      (k₂ : ∀ a i, i ∉ Set.range σ → (eA M c b).app _ (t a i) = 0) :
      ∃ q : M.V ⟶ (partF c b).obj M, q ≫ partι c b M = eA M c b ∧
        IsLat Z h (fun k => x (σ k)) d d' ((partF c b).obj M) fun a k => q.app _ (t a (σ k)) := by
    have hid := eA_idem M hM c b ha (ht.frame a₀) fun i => by
      by_cases hi : i ∈ Set.range σ
      · obtain ⟨k, rfl⟩ := hi
        exact Or.inl (k₁ _ _)
      · exact Or.inr (k₂ _ _ hi)
    have hm : Mono (partι c b M) := inferInstanceAs (Mono (kernel.ι (𝟙 M.V - eA M c b)))
    let q : M.V ⟶ (partF c b).obj M := kernel.lift _ _ hid
    have hq : q ≫ partι c b M = eA M c b := kernel.lift_ι _ _ _
    have hi : partι c b M ≫ eA M c b = partι c b M := by
      have := kernel.condition (𝟙 M.V - eA M c b)
      rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at this
      exact this.symm
    have hiq : partι c b M ≫ q = 𝟙 _ := by
      rw [← cancel_mono (partι c b M), Category.assoc, hq, hi, Category.id_comp]
    have happ {U : B.X.Opens} (u : Γ(M.V, U)) : (partι c b M).app U (q.app U u) = (eA M c b).app U u :=
      congrArg (fun φ => Scheme.Modules.Hom.app φ U u) hq
    refine ⟨q, hq, SummandLat.isLat_summand Z h (partι c b M) q hiq σ hσ hM x d d' t ht
      (fun a k => (happ _).trans (k₁ a k)) fun a i hi' => ?_⟩
    have e : q.app _ (t a i) = q.app _ ((partι c b M).app _ (q.app _ (t a i))) :=
      (congrArg (fun φ => Scheme.Modules.Hom.app φ _ (q.app _ (t a i))) hiq).symm
    rw [e, happ, k₂ a i hi', map_zero]
  have comm {U : B.X.Opens} (u : Γ(P.E'.V, U)) :
      (eA P.E c b).app U (P.ψ.hom.app U u) = P.ψ.hom.app U ((eA P.E' c b).app U u) :=
    (congrArg (fun φ => Scheme.Modules.Hom.app φ U u) (eA_comm P.ψ c b)).symm
  obtain ⟨q', hq', k'⟩ := key P.E' (hr ▸ P.vb') s d h₁ hin hout
  obtain ⟨q, hq, k⟩ := key P.E (hr ▸ P.vb) _ (!d) h₂ (fun a k => by rw [comm, hin])
    fun a i hi => by rw [comm, hout a i hi, map_zero]
  have hm : Mono (partι c b P.E) := inferInstanceAs (Mono (kernel.ι (𝟙 P.E.V - eA P.E c b)))
  have nat : (partF c b).map P.ψ ≫ partι c b P.E = partι c b P.E' ≫ P.ψ.hom := kernel.lift_ι _ _ _
  have e : q' ≫ (partF c b).map P.ψ = P.ψ.hom ≫ q := by
    rw [← cancel_mono (partι c b P.E), Category.assoc, nat, ← Category.assoc, hq', Category.assoc, hq, eA_comm]
  refine ⟨rank_eq vb' ha (k'.frame a₀), fun a k => q'.app _ (s a (σ k)), k', ?_⟩
  have e' : (fun (a : Fin Z.m) (k : Fin m') => ((partF c b).map P.ψ).app _ (q'.app _ (s a (σ k)))) =
      fun a k => q.app _ (P.ψ.hom.app _ (s a (σ k))) :=
    funext fun a => funext fun k => congrArg (fun φ => Scheme.Modules.Hom.app φ _ (s a (σ k))) e
  exact e' ▸ k
end GlobalTheory.ChainParts.LatPart
