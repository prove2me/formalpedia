-- Prove2me | solution 1 for GlobalTheory.MumfordCohom.finrank_cechLB_translDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:34:37.078546+00:00
-- url     : https://prove2.me/submissions/218e07bc-5596-4eeb-ab4f-ecf58195880e

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_5c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrdegEqOfLocallyIsStandardSmoothOfRelativeDimens
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBPullIsoOfIsOpenImmersion
import Definitions.hex_d0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsAffineOpenBiInfOfLe
import Definitions.hex_ff.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfPoints
import Definitions.hex_20.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankMumfordBundleCechHomologyOriginStatement
import Definitions.hex_42.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleCechCohomologyFinrank
import Theorems.hex_d1.hex_7d.Thm_GlobalTheory_MumfordCohom_exists_cover_point
import Theorems.hex_6e.hex_55.Thm_GlobalTheory_MumfordCohom_isAffineOpen_preimage_inf
import Theorems.hex_9d.hex_a2.Thm_GlobalTheory_MumfordCohom_acyclic_cechLB_of_acyclic
import Theorems.hex_c6.hex_05.Thm_GlobalTheory_MumfordCohom_nonempty_cech_sliceFst_iso
import Theorems.hex_39.hex_d9.Thm_GlobalTheory_MumfordCohom_over_affineOpen
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_86.hex_b0.Thm_GlobalTheory_AbProj_abelian_projective_baseChange
import Theorems.hex_5b.hex_28.Thm_GlobalTheory_AffineCover_exists_cover
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_ce.hex_0a.Thm_GlobalTheory_MumfordAway_acyclic_away
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_05.hex_23.Thm_GlobalTheory_T_finrank_mumfordBundle_cech_homology_origin
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_fa.hex_9e.Thm_GlobalTheory_forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_65.hex_41.Thm_GlobalTheory_trdeg_eq_of_smoothOfRelativeDimension
import Theorems.hex_20.hex_da.Thm_P2M_GlobalTheory_AbLaw_cechLB_homology_equiv_trunc__da0132300080
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.MumfordCohom
variable {K : Type} [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K)))
namespace GlobalTheory.MumfordCohom
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (κ : Type) [LinearOrder κ] [Fintype κ] (D : κ → (P.A ⊗ P.A).left.Opens), (∀ i, IsAffineOpen (D i)) → ⨆ i, D i = ⊤ → ∀ n, Module.finrank K ((cechLB (P.A ⊗ P.A).hom (translDiff P.A P.L (𝟙 P.A)) D).homology n) = if n = P.g then 1 else 0 := by
  intro K _ _ P κ _ _ D hD hc n
  obtain ⟨B, hB, hBc⟩ := AffineCover.exists_cover
    forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
    trdeg_eq_of_smoothOfRelativeDimension K P
  have hsep : IsSeparated P.A.hom := (AbProj.abelian_projective_baseChange K P).1.2
  have hpr : IsProper P.A.hom := P.isAb.proper
  have : P.A.left.IsSeparated := ⟨by
    rw [← terminal.comp_from P.A.hom]
    infer_instance⟩
  have : CompactSpace P.A.left := QuasiCompact.compactSpace_of_compactSpace P.A.hom
  let q₀ : (𝟙_ (Over (Spec (CommRingCat.of K)))).left := IsLocalRing.closedPoint K
  have hq (q : (𝟙_ (Over (Spec (CommRingCat.of K)))).left) : q = q₀ :=
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  have ho : IsClosed {η[P.A].left q₀} := by
    rw [← Set.image_singleton]
    refine η[P.A].left.isClosedEmbedding.isClosedMap _ ?_
    rw [show ({q₀} : Set _) = Set.univ from Set.eq_univ_of_forall hq]
    exact isClosed_univ
  obtain ⟨r, V, hV, hVc, hV₀, hV₁⟩ := exists_cover_point P.A.left _ ho
  have hM : (translDiff P.A P.L (𝟙 P.A)).IsLB := LB.isLB_linComb P.isLB _ _
  have hsep' : IsSeparated (P.A ⊗ P.A).hom := by
    rw [← Over.w (fst P.A P.A)]
    have : IsSeparated (fst P.A P.A).left :=
      inferInstanceAs (IsSeparated (pullback.fst P.A.hom P.A.hom))
    infer_instance
  obtain ⟨e₁⟩ := cechLB_homology_equiv_trunc₂ K _ (P.A ⊗ P.A).hom _ κ D _ (fun i => (snd P.A P.A).left ⁻¹ᵁ B i) _
    (fun j => (fst P.A P.A).left ⁻¹ᵁ V j) hM hsep' hD hc
    (by rw [← Scheme.Hom.preimage_iSup, hBc, Scheme.Hom.preimage_top])
    (by rw [← Scheme.Hom.preimage_iSup, hVc, Scheme.Hom.preimage_top])
    (fun i _ h => isAffineOpen_preimage_inf _ (hB i) h)
    (fun j _ h => isAffineOpen_preimage_inf _ (hV j) h)
    (fun i j => (over_affineOpen P (hV j) B hB hBc _ hM).1 i) n
  have e₂ := trunc₂HomologyIsoFstSingleton (0 : Fin (r + 1)) (secCube (P.A ⊗ P.A).hom
    (translDiff P.A P.L (𝟙 P.A)) fun u : Fin (P.g + 1) ⊕ₗ Fin (r + 1) =>
      Sum.elim (fun i => (snd P.A P.A).left ⁻¹ᵁ B i) (fun j => (fst P.A P.A).left ⁻¹ᵁ V j) (ofLex u))
    (fun t ht ht' => by
      have hVt : IsAffineOpen (⨅ j ∈ t, V j) :=
        IsAffineOpen.biInf _ t.finite_toSet ht fun j _ => hV j
      obtain ⟨j, hj, hj₀⟩ : ∃ j ∈ t, j ≠ 0 := by
        by_contra! h
        exact ht' (Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨ht, h⟩)
      obtain ⟨-, Y, π, f, E, H, hE, hEc, ⟨i₁⟩⟩ := over_affineOpen P hVt B hB hBc _ hM
      obtain ⟨i₂⟩ := nonempty_cech_sliceFst_iso (P.A ⊗ P.A).hom (translDiff P.A P.L (𝟙 P.A))
        (fun i => (snd P.A P.A).left ⁻¹ᵁ B i) (fun j => (fst P.A P.A).left ⁻¹ᵁ V j) t _
        (preimage_biInf V (fst P.A P.A).left t)
      have h := MumfordAway.acyclic_away K P Γ(P.A.left, ⨅ j ∈ t, V j) hVt.fromSpec Y π f H inferInstance
        (fun p q hpq => by
          have hp : hVt.fromSpec p ∈ (⨅ j ∈ t, V j : P.A.left.Opens) :=
            hVt.range_fromSpec.le ⟨p, rfl⟩
          rw [hpq, hq q] at hp
          exact hV₁ j hj₀ (biInf_le V hj hp)) _ E hE hEc
      exact fun m => (acyclic_cechLB_of_acyclic f _ _ E h m).of_iso (i₁ ≪≫ i₂)) n
  obtain ⟨-, Y, π, f, E, H, hE, hEc, ⟨i₁⟩⟩ := over_affineOpen P (hV 0) B hB hBc _ hM
  obtain ⟨i₂⟩ := nonempty_cech_sliceFst_iso (P.A ⊗ P.A).hom (translDiff P.A P.L (𝟙 P.A))
    (fun i => (snd P.A P.A).left ⁻¹ᵁ B i) (fun j => (fst P.A P.A).left ⁻¹ᵁ V j) {0}
    ((fst P.A P.A).left ⁻¹ᵁ V 0) (by simp)
  obtain ⟨p, hp⟩ := (hV 0).range_fromSpec.ge hV₀
  have h := (T.finrank_mumfordBundle_cech_homology_origin K P Γ(P.A.left, V 0) (hV 0).fromSpec Y π f H inferInstance ⟨p, q₀, hp⟩
    E hE hEc n).2
  rw [← h]
  exact (e₁ ≪≫ₗ (e₂ ≪≫ (HomologicalComplex.homologyMapIso (i₁ ≪≫ i₂) n).symm).toLinearEquiv).finrank_eq
end GlobalTheory.MumfordCohom
