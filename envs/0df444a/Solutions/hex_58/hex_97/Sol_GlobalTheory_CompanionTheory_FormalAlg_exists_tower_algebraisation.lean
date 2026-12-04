-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.exists_tower_algebraisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:18:45.708455+00:00
-- url     : https://prove2.me/submissions/2c4557ca-cced-4006-b190-c730d5cd8471

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_f1.hex_7c.Thm_GlobalTheory_CompanionTheory_FormalAlg_rel_of_secMaps
import Theorems.hex_08.hex_b5.Thm_GlobalTheory_CompanionTheory_FormalAlg_veryAmpleBy_comp_spec
import Theorems.hex_51.hex_6d.Thm_GlobalTheory_CompanionTheory_FormalAlg_isPullback_thickMap
import Theorems.hex_43.hex_98.Thm_GlobalTheory_CompanionTheory_FormalAlg_secQuad_of_secMaps
import Theorems.hex_5f.hex_1c.Thm_GlobalTheory_CompanionTheory_FormalAlg_exists_iso_pull_pull
import Theorems.hex_ec.hex_17.Thm_GlobalTheory_CompanionTheory_FormalAlg_toProj_comp_of_secMaps
import Theorems.hex_34.hex_21.Thm_GlobalTheory_CompanionTheory_FormalAlg_isHomogeneous_quadric
import Theorems.hex_fc.hex_06.Thm_GlobalTheory_CompanionTheory_FormalAlg_quadric_app_iff
import Theorems.hex_1c.hex_92.Thm_GlobalTheory_CompanionTheory_FormalAlg_app_eq_zero_of_thickenings
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_7b.hex_5e.Thm_GlobalTheory_AbLaw_veryAmpleBy_of_isNilpotent
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_35.hex_2e.Thm_GlobalTheory_Cartier_SecMaps_nonzeroLocus_eq
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_13.hex_ce.Thm_GlobalTheory_CompanionTheory_FormalClosed_mem_of_forall_mem_over_closedFibre
import Theorems.hex_50.hex_47.Thm_GlobalTheory_Degen_FormalEmb_tower
import Theorems.hex_70.hex_91.Thm_GlobalTheory_Degen_isNilpotent_ker_factor_pow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_e0.hex_1f.Thm_GlobalTheory_ProjSpace_secMaps_toProjIso
import Theorems.hex_d2.hex_64.Thm_GlobalTheory_ProjSpace_veryAmpleBy_secPull_coord
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_Unif_PolyStep_tower
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution : GEClosedProj → ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R), IsAdicComplete I R → ∀ (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left), (∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e)) → ∀ (E : ∀ e, LB (Y e).left) (w : ∀ e, LB.Iso (E e) ((E (e + 1)).pull (β e))), (∀ e, (E e).IsLB ∧ (w e).IsGen) → ∀ (m : ℕ) (z : ∀ e, Fin (m + 1) → LB.Sec (E e)), (∀ e j, SecMaps (w e) (z e j) (Cartier.secPull (z (e + 1) j) (β e))) → VeryAmpleBy (Y 0).hom (E 0) (z 0) → ∃ (X : Over (Spec (CommRingCat.of R))) (Q : LB X.left) (ζ : Fin (m + 1) → LB.Sec Q) (b : ∀ e, (Y e).left ⟶ X.left) (ω : ∀ e, LB.Iso (Q.pull (b e)) (E e)), Q.IsLB ∧ IsProper X.hom ∧ VeryAmpleBy X.hom Q ζ ∧ (∀ e, IsPullback (b e) (Y e).hom X.hom (thick R I e)) ∧ (∀ e, β e ≫ b (e + 1) = b e) ∧ (∀ e, (ω e).IsGen) ∧ (∀ e j, SecMaps (ω e) (Cartier.secPull (ζ j) (b e)) (z e j)) ∧ (∀ i₁ i₂ i₃ i₄, (∀ e (c : (E e).ι), (z e i₁).f c * (z e i₂).f c = (z e i₃).f c * (z e i₄).f c) → ∀ c : Q.ι, (ζ i₁).f c * (ζ i₂).f c = (ζ i₃).f c * (ζ i₄).f c) ∧ (∀ S : Set (Fin (m + 1)), (⨆ i ∈ S, nonzeroLocus (z 0 i) = ⊤) → ⨆ i ∈ S, nonzeroLocus (ζ i) = ⊤) := by
  intro hge R _ _ I hc Y β hβ E w hE m z hz hva
  have hVA : ∀ e, VeryAmpleBy (Y e).hom (E e) (z e) := by
    rintro (_ | e)
    · exact hva
    · obtain ⟨j₀, hj, w', hw, hr⟩ := GlobalTheory.Degen.FormalEmb.tower I Y β hβ E w hE z
        (fun e j => rel_of_secMaps (hz e j)) e
      exact GlobalTheory.AbLaw.veryAmpleBy_of_isNilpotent _ _ _ (Ideal.Quotient.factor_surjective _)
        (GlobalTheory.Degen.isNilpotent_ker_factor_pow I _) _ _ _ _ j₀ hj _ _ w' m _ _ (hE _).1 (hE _).1
        ((isGen_iff _).2 hw) hr hva
  let π : ∀ e, (Y e).left ⟶ Spec (CommRingCat.of R) := fun e => (Y e).hom ≫ thick R I e
  have hVR : ∀ e, VeryAmpleBy (π e) (E e) (z e) := fun e =>
    veryAmpleBy_comp_spec _ Ideal.Quotient.mk_surjective _ (hVA e)
  have hs : ∀ e, ⨆ i, nonzeroLocus (z e i) = ⊤ := fun e => (hVA e).1
  let φ : ∀ e, (Y e).left ⟶ PSpace R m := fun e => toProj (π e) (z e) (hs e)
  have hφc : ∀ e, IsClosedImmersion (φ e) := fun e => ((veryAmpleBy_iff _ _).1 (hVR e)).2
  have hφs : ∀ e, φ e ≫ PSpace.str R m = π e := fun e => toProj_str _ _ _
  have hπ : ∀ e, β e ≫ π (e + 1) = π e := fun e => by
    simp only [π]
    rw [← Category.assoc, (hβ e).w, Category.assoc, thickTrans_comp]
  have hφβ : ∀ e, β e ≫ φ (e + 1) = φ e := fun e =>
    toProj_comp_of_secMaps (β e) (π (e + 1)) (π e) (hπ e) _ _ _ _ (w e) (hz e)
  let P : Over (Spec (CommRingCat.of R)) := Over.mk (GroundTheory.Arith.SchemeCoh.ProjSpace.toSpecBase R m)
  let i : ∀ e, (Y e).left ⟶ (thickObj R I e P).left := fun e =>
    pullback.lift (f := P.hom) (g := thick R I e) (φ e) (Y e).hom (hφs e)
  have hifst : ∀ e, i e ≫ pullback.fst P.hom (thick R I e) = φ e := fun e => pullback.lift_fst _ _ _
  have hisnd : ∀ e, i e ≫ pullback.snd P.hom (thick R I e) = (Y e).hom := fun e => pullback.lift_snd _ _ _
  have hic : ∀ e, IsClosedImmersion (i e) := fun e => by
    have : IsClosedImmersion (i e ≫ pullback.fst P.hom (thick R I e)) := by
      rw [hifst]; exact hφc e
    have : IsClosedImmersion (thick R I e) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    exact IsClosedImmersion.of_comp _ (pullback.fst P.hom (thick R I e))
  have hipb : ∀ e, IsPullback (β e) (i e) (i (e + 1)) (thickMap R I e P) := fun e => by
    refine IsPullback.of_bot ?_ ?_ (isPullback_thickMap I P e)
    · rw [hisnd, hisnd]; exact hβ e
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hifst]
        exact (hφβ e).trans ((hifst e).symm.trans (congrArg (i e ≫ ·)
          ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm))
      · rw [Category.assoc, Category.assoc, hisnd]
        exact (hβ e).w.trans ((congrArg (· ≫ _) (hisnd e).symm).trans ((Category.assoc _ _ _).trans
          (congrArg (i e ≫ ·) (pullback.lift_snd _ _ _).symm)))
  obtain ⟨C', j, b, hj, hb, hbc⟩ := hge R I hc m (fun e => (Y e).left) i β hic hipb
  let j' : C' ⟶ PSpace R m := j
  have hj' : IsClosedImmersion j' := hj
  have hbφ : ∀ e, b e ≫ j' = φ e := fun e => (hb e).w.trans (hifst e)
  let X : Over (Spec (CommRingCat.of R)) := Over.mk (j' ≫ PSpace.str R m)
  have hX : IsProper X.hom := by
    have := isProper_str R m
    change IsProper (j' ≫ PSpace.str R m)
    infer_instance
  choose ω hωg hωs using fun e => exists_iso_pull_pull (π e) (z e) (hs e) j' (b e) (hbφ e)
  have hpb : ∀ e, IsPullback (b e) (Y e).hom X.hom (thick R I e) := fun e => by
    have h := (hb e).paste_vert (IsPullback.of_hasPullback P.hom (thick R I e))
    rw [hisnd] at h
    exact h
  have hQ : ((O1 R m).pull j').IsLB := LB.isLB_pull (O1_isLB R m) j'
  refine ⟨X, (O1 R m).pull j', fun l => Cartier.secPull (coord R m l) j', b, ω, hQ, hX,
    veryAmpleBy_secPull_coord j', hpb, hbc, hωg, hωs, ?_, ?_⟩
  · intro a₁ a₂ a₃ a₄ H c
    have hq : ∀ e i₀, ((b e ≫ j').app (chart R m i₀)).hom (MvPolynomial.aeval (ratio R m i₀)
        (MvPolynomial.X a₁ * MvPolynomial.X a₂ - MvPolynomial.X a₃ * MvPolynomial.X a₄ :
          MvPolynomial (Fin (m + 1)) R)) = 0 := fun e => by
      rw [hbφ e]
      exact (quadric_app_iff (φ e) a₁ a₂ a₃ a₄).1 fun k =>
        secQuad_of_secMaps (hE e).1 (toProjIso (π e) (z e) (hs e)) (secMaps_toProjIso _ _ _ a₁)
          (secMaps_toProjIso _ _ _ a₂) (secMaps_toProjIso _ _ _ a₃) (secMaps_toProjIso _ _ _ a₄) (H e) k
    exact (quadric_app_iff j' a₁ a₂ a₃ a₄).2 (fun i₀ => app_eq_zero_of_thickenings I hc X hX j'
      (fun e => (Y e).left) b (fun e => (Y e).hom) hpb
      (fun e => by rw [hbφ e]; have := hφc e; infer_instance) _ (isHomogeneous_quadric _ _ _ _) hq i₀) c
  · intro S hS
    have : UniversallyClosed X.hom := inferInstance
    refine top_unique fun x _ => ?_
    refine GlobalTheory.CompanionTheory.FormalClosed.mem_of_forall_mem_over_closedFibre (IsAdicComplete.le_jacobson_bot I) X.hom
      (W := ((⨆ i ∈ S, nonzeroLocus (Cartier.secPull (coord R m i) j') : X.left.Opens) : Set X.left))
      (TopologicalSpace.Opens.isOpen _) (fun x hx => ?_) x
    have hx' : X.hom x ∈ PrimeSpectrum.zeroLocus (RingHom.ker (Ideal.Quotient.mk (I ^ (0 + 1))) : Set R) :=
      fun a ha => hx (by simpa [Ideal.Quotient.eq_zero_iff_mem] using ha)
    rw [← range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective] at hx'
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, thick R I 0 y₀ = X.hom x := hx'
    obtain ⟨t, ht, -⟩ := Scheme.Pullback.exists_preimage_pullback x y₀ hy₀.symm
    have hy : b 0 ((hpb 0).isoPullback.inv t) = x := by
      rw [← ht, ← (hpb 0).isoPullback_inv_fst]
      rfl
    have hm : (hpb 0).isoPullback.inv t ∈ ⨆ i ∈ S, nonzeroLocus (z 0 i) := by rw [hS]; trivial
    simp only [TopologicalSpace.Opens.mem_iSup] at hm
    obtain ⟨i₀, hi, hm⟩ := hm
    have e₁ := (hωs 0 i₀).nonzeroLocus_eq (LB.isLB_pull hQ _) (hE 0).1
    rw [Cartier.nonzeroLocus_secPull] at e₁
    rw [← e₁] at hm
    have hm' : b 0 ((hpb 0).isoPullback.inv t) ∈ nonzeroLocus (Cartier.secPull (coord R m i₀) j') := hm
    rw [hy] at hm'
    change x ∈ (⨆ i ∈ S, nonzeroLocus (Cartier.secPull (coord R m i) j') : X.left.Opens)
    simp only [TopologicalSpace.Opens.mem_iSup]
    exact ⟨i₀, hi, hm'⟩
end GlobalTheory.CompanionTheory.FormalAlg
