-- Prove2me | solution 1 for UpperTheory.V.Base.shaModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:59:06.827144+00:00
-- url     : https://prove2.me/submissions/1fe140b9-51ac-48b0-a034-0d0fd65ab71a

import Definitions.hex_0a.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ConjStableShaFam
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_40.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_SelTransport
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_ee.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbFam
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaInfl
import Definitions.hex_14.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_NonemptyH0GlobalEquivGaloisImage
import Definitions.hex_97.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ShaModel
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
import Theorems.hex_d0.hex_1b.Thm_ReciprocityTheory_Gal_continuous_toGS
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_33.hex_5f.Thm_UpperTheory_V_Base_galEmbFam
import Theorems.hex_74.hex_3a.Thm_UpperTheory_V_Base_galEmbTop
import Theorems.hex_39.hex_b6.Thm_UpperTheory_V_Base_places
import Theorems.hex_8a.hex_bd.Thm_UpperTheory_V_Base_range_galEmb
import Theorems.hex_af.hex_f5.Thm_UpperTheory_V_Base_selTransport
import Theorems.hex_7e.hex_ae.Thm_UpperTheory_V_LDataCardLeFinrank_contAction_qzG
import Theorems.hex_78.hex_5f.Thm_UpperTheory_V_LDataCardLeFinrank_shaInfl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base
private theorem resH1_injective_of_surjective {R G H M : Type} [CommRing R] [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] (ρ : Representation R G M) (π : H →* G) (hπ : Continuous π)
    (hs : Function.Surjective π) : Function.Injective (resH1 ρ π hπ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    rw [LinearMap.mem_ker, resH1, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨m, hm⟩ := hx
    refine ⟨m, ?_⟩
    funext g
    obtain ⟨h, rfl⟩ := hs g
    have := congrFun hm h
    simpa [d0, restrictCocycles1] using this
private theorem resH1_bot_eq_zero {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] (ρ : Representation R G M) (x : H1 ρ) :
    resH1 ρ (⊥ : Subgroup G).subtype continuous_subtype_val x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    simp only [resH1, Submodule.mapQ_apply]
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨0, ?_⟩
    funext u
    obtain ⟨u, hu⟩ := u
    rw [Subgroup.mem_bot] at hu
    subst hu
    have h1 := z.2.2 1 1
    simp at h1
    simp [d0, restrictCocycles1, h1]
private theorem resH1_eq_zero_of_le {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] (ρ : Representation R G M) {K L : Subgroup G} (h : K ≤ L) (x : H1 ρ)
    (hx : resH1 ρ L.subtype continuous_subtype_val x = 0) :
    resH1 ρ K.subtype continuous_subtype_val x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    simp only [resH1, Submodule.mapQ_apply] at hx ⊢
    rw [Submodule.Quotient.mk_eq_zero] at hx ⊢
    obtain ⟨m, hm⟩ := hx
    refine ⟨m, ?_⟩
    funext u
    have := congrFun hm ⟨u.1, h u.2⟩
    simpa [d0, restrictCocycles1] using this
private theorem resU_resH1_subtype_eq {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] (ρ : Representation R G M) {U' U : Subgroup G} (h : U' ≤ U) (x : H1 ρ) :
    resU ρ h (resH1 ρ U.subtype continuous_subtype_val x) = resH1 ρ U'.subtype continuous_subtype_val x := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    obtain ⟨z', hz', hz'u⟩ := resU_mk ρ h (restrictCocycles1 ρ U.subtype continuous_subtype_val z)
    simp only [resH1, Submodule.mapQ_apply] at hz' ⊢
    rw [hz']
    congr 1
    ext u
    simp [hz'u, restrictCocycles1]
private theorem resH1_subtype_whole_bijective_sha {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] (ρ : Representation R G M) :
    Function.Bijective (resH1 ρ (⊤ : Subgroup G).subtype continuous_subtype_val) := by
  refine ⟨resH1_injective_of_surjective ρ _ _ (fun g => ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩), ?_⟩
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H z' =>
    have hz : (fun g : G => (z' : (⊤ : Subgroup G) → M) ⟨g, Subgroup.mem_top g⟩) ∈ Z1 ρ := by
      refine ⟨z'.2.1.comp (continuous_id.subtype_mk _), fun g h => ?_⟩
      exact z'.2.2 ⟨g, Subgroup.mem_top g⟩ ⟨h, Subgroup.mem_top h⟩
    refine ⟨Submodule.Quotient.mk ⟨_, hz⟩, ?_⟩
    simp only [resH1, Submodule.mapQ_apply]
    congr 1
private theorem mem_shaAbs_iff_resH1_whole_mem_locSel {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (l : ℕ) [Fact l.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[l] M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul ℤ_[l] M] (ρ : Representation ℤ_[l] (G E Ω) M)
    (S : Set (HeightOneSpectrum (𝓞 E))) (hS : S = Above E l) (x : H1 ρ) :
    x ∈ LDataCardLeFinrank.ShaAbs ρ S ↔
      resH1 ρ (⊤ : Subgroup (G E Ω)).subtype continuous_subtype_val x ∈ LocSel ρ ⊤ (shaFam E Ω l) := by
  subst hS
  have key : ∀ D : Subgroup (G E Ω),
      resU ρ (LocSel._proof_1 ⊤ D) (resH1 ρ (⊤ : Subgroup (G E Ω)).subtype continuous_subtype_val x) = 0 ↔
        resH1 ρ D.subtype continuous_subtype_val x = 0 := by
    intro D
    rw [resU_resH1_subtype_eq]
    exact ⟨resH1_eq_zero_of_le ρ (le_inf le_top le_rfl) x, resH1_eq_zero_of_le ρ inf_le_right x⟩
  simp only [LDataCardLeFinrank.ShaAbs, LocSel, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, key]
  constructor
  · rintro ⟨h1, h2⟩ D hD
    rcases hD with ⟨A, hA, rfl⟩ | ⟨A, rfl⟩
    · have hA' : A ≠ ⊤ := fun h => ((places E Ω l A).2.1 h).2 hA
      obtain ⟨v, hv⟩ := (places E Ω l A).1 hA'
      exact h1 v (((places E Ω l A).2.2.1 v hv).1 hA) A hv
    · by_cases hT : A = ⊤
      · rw [((places E Ω l A).2.1 hT).1]
        exact resH1_bot_eq_zero ρ x
      · obtain ⟨v, hv⟩ := (places E Ω l A).1 hT
        by_cases hvS : v ∈ Above E l
        · exact resH1_eq_zero_of_le ρ (Ine_le_Dec A) x (h1 v hvS A hv)
        · exact h2 v hvS A hv
  · intro h
    refine ⟨fun v hv A hA => h _ (Or.inl ⟨A, ((places E Ω l A).2.2.1 v hA).2 hv, rfl⟩),
      fun v _ A _ => h _ (Or.inr ⟨A, rfl⟩)⟩
private theorem qzTw_comp_toGS_eq_qzG {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {l : ℕ} [Fact l.Prime] (D : LData E Ω l) (e : ℤ) :
    MonoidHom.comp (qzTw D e) (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 E)))) = LDataCardLeFinrank.qzG E Ω l e := by
  have h1 : (D.chi ^ (-e)).comp (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 E)))) = cycZ E Ω l ^ (-e) := by
    rw [← D.hchi]
    ext σ
    simp
  unfold qzTw LDataCardLeFinrank.qzG
  rw [← h1]
  rfl
private theorem qzTw_contAction {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {l : ℕ} [Fact l.Prime] (D : LData E Ω l) (e : ℤ) : ReciprocityTheory.Gal.ContAction (qzTw D e) := by
  have hq : Topology.IsQuotientMap
      (Prod.map (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 E)))) (id : QZ l → QZ l)) :=
    (IsOpenQuotientMap.prodMap ⟨QuotientGroup.mk_surjective, continuous_toGS Ω _, QuotientGroup.isOpenMap_coe⟩
      IsOpenQuotientMap.id).isQuotientMap
  unfold ReciprocityTheory.Gal.ContAction
  rw [hq.continuous_iff]
  have := LDataCardLeFinrank.contAction_qzG (F := E) (Ω := Ω) (l := l) e
  rw [← qzTw_comp_toGS_eq_qzG D e] at this
  exact this
private theorem sha_exists_cocycle_lift_whole {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {l : ℕ} [Fact l.Prime] (D : LData E Ω l) (e : ℤ) (ρ' : Representation ℤ_[l] (G E Ω) (QZ l))
    (hρ' : MonoidHom.comp (qzTw D e) (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 E)))) = ρ')
    (𝒟 : Set (Subgroup (G E Ω))) (h𝒟 : shaFam E Ω l = 𝒟) :
    ∃ Ψ : Sha D e ≃ₗ[ℤ_[l]] LocSel ρ' ⊤ 𝒟, ∀ (x : Sha D e) (z : Z1 (qzTw D e)),
      x.1 = Submodule.Quotient.mk z → ∃ w : Z1U ρ' ⊤, (Ψ x).1 = Submodule.Quotient.mk w ∧
        ∀ σ : G E Ω, (w : (⊤ : Subgroup (G E Ω)) → QZ l) ⟨σ, Subgroup.mem_top σ⟩ =
          (z : GS Ω (D.S : Set (HeightOneSpectrum (𝓞 E))) → QZ l) (toGS Ω _ σ) := by
  subst hρ' h𝒟
  have hsurj : Function.Surjective (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 E)))) := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨g, rfl⟩
  have hinj := resH1_injective_of_surjective (qzTw D e) _ (continuous_toGS Ω _) hsurj
  have hmapS := LDataCardLeFinrank.shaInfl E Ω D.S D.A D.hA ℤ_[l] (QZ l) (qzTw D e) (qzTw_contAction D e)
  have hbij := resH1_subtype_whole_bijective_sha (MonoidHom.comp (qzTw D e) (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 E)))))
  have hEq : Submodule.map (resH1 _ (⊤ : Subgroup (G E Ω)).subtype continuous_subtype_val)
      (LDataCardLeFinrank.ShaAbs (MonoidHom.comp (qzTw D e) (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 E))))) (D.S : Set _)) =
      LocSel (MonoidHom.comp (qzTw D e) (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 E))))) ⊤ (shaFam E Ω l) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_shaAbs_iff_resH1_whole_mem_locSel l _ _ D.hS x).1 hx
    · intro hy
      obtain ⟨x, rfl⟩ := hbij.2 y
      exact ⟨x, (mem_shaAbs_iff_resH1_whole_mem_locSel l _ _ D.hS x).2 hy, rfl⟩
  refine ⟨((Submodule.equivMapOfInjective _ hinj (Sha D e)).trans (LinearEquiv.ofEq _ _ hmapS)).trans
    (((LinearEquiv.ofBijective _ hbij).submoduleMap _).trans (LinearEquiv.ofEq _ _ hEq)), ?_⟩
  intro x z hz
  refine ⟨restrictCocycles1 _ _ continuous_subtype_val (restrictCocycles1 _ _ (continuous_toGS Ω _) z), ?_, fun σ => rfl⟩
  change (resH1 (MonoidHom.comp (qzTw D e) (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 E))))) (⊤ : Subgroup (G E Ω)).subtype
      continuous_subtype_val) ((resH1 (qzTw D e) (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 E)))) (continuous_toGS Ω _)) x.1) = _
  rw [hz]
  rfl
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base
namespace UpperTheory.V.Base
theorem _root_.solution :
    ∀ (k E Ω : Type) [Field k] [NumberField k] [Field E] [NumberField E] [Field Ω] [Algebra k E] [Algebra k Ω] [Algebra E Ω]
      [IsScalarTower k E Ω] [IsAlgClosure k Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (D : LData E Ω l) (e : ℤ),
      ∃ Φ : Sha D e ≃ₗ[ℤ_[l]] ShaU (LDataCardLeFinrank.qzG k Ω l e) l (galOf k E Ω), ∀ x, Infl k D e x.1 (Φ x).1 := by
  intro k E Ω _ _ _ _ _ _ _ _ _ _ _ l _ D e
  obtain ⟨_, hfam, _, hrep⟩ := galEmbFam k E Ω l
  obtain ⟨hemb, _, _⟩ := galEmbTop k E Ω
  have hmap : Subgroup.map (galEmb k E Ω) ⊤ = galOf k E Ω := by
    rw [← MonoidHom.range_eq_map, range_galEmb]
  obtain ⟨Φ, hΦ⟩ := selTransport ℤ_[l] (G k Ω) (QZ l) (LDataCardLeFinrank.qzG k Ω l e) (G E Ω) (galEmb k E Ω) hemb ⊤
    (galOf k E Ω) hmap (shaFam k Ω l)
  obtain ⟨Ψ, hΨ⟩ := sha_exists_cocycle_lift_whole D e (MonoidHom.comp (LDataCardLeFinrank.qzG k Ω l e) (galEmb k E Ω))
    ((qzTw_comp_toGS_eq_qzG D e).trans (hrep e).symm) _ hfam.symm
  have hr : ∀ u : galOf k E Ω, (u : G k Ω) ∈ Set.range (galEmb k E Ω) := fun u => by
    have hu : (u : G k Ω) ∈ (galEmb k E Ω).range := by
      rw [range_galEmb]
      exact u.2
    exact hu
  let ψ : galOf k E Ω → G E Ω := fun u => hemb.toHomeomorph.symm ⟨u.1, hr u⟩
  have hψc : Continuous ψ := hemb.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hψ : ∀ u, galEmb k E Ω (ψ u) = u := fun u =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨u.1, hr u⟩)
  have hψm : ∀ u v, ψ (u * v) = ψ u * ψ v := fun u v => hemb.injective (by rw [map_mul, hψ, hψ, hψ]; rfl)
  refine ⟨Ψ.trans Φ, fun x => ?_⟩
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ x.1
  obtain ⟨w, hw1, hw2⟩ := hΨ x z hz.symm
  have hz'' : (fun u : galOf k E Ω => (w : (⊤ : Subgroup (G E Ω)) → QZ l) ⟨ψ u, Subgroup.mem_top _⟩) ∈
      Z1U (LDataCardLeFinrank.qzG k Ω l e) (galOf k E Ω) := by
    refine ⟨w.2.1.comp (hψc.subtype_mk _), fun u v => ?_⟩
    have hw := w.2.2 ⟨ψ u, Subgroup.mem_top _⟩ ⟨ψ v, Subgroup.mem_top _⟩
    have e1 : (⟨ψ (u * v), Subgroup.mem_top _⟩ : (⊤ : Subgroup (G E Ω))) =
        ⟨ψ u, Subgroup.mem_top _⟩ * ⟨ψ v, Subgroup.mem_top _⟩ := Subtype.ext (hψm u v)
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hw ⊢
    rw [e1, hw, hψ]
  have hmem : Submodule.Quotient.mk w ∈ LocSel (MonoidHom.comp (LDataCardLeFinrank.qzG k Ω l e) (galEmb k E Ω)) ⊤
      (Subgroup.comap (galEmb k E Ω) '' shaFam k Ω l) := hw1 ▸ (Ψ x).2
  have hx : Ψ x = ⟨Submodule.Quotient.mk w, hmem⟩ := Subtype.ext hw1
  have hcomp := hΦ w ⟨_, hz''⟩ hmem (fun u' u hu => by
    obtain ⟨u', hu'⟩ := u'
    obtain ⟨u, hu2⟩ := u
    change (w : (⊤ : Subgroup (G E Ω)) → QZ l) ⟨ψ ⟨u, hu2⟩, Subgroup.mem_top _⟩ =
      (w : (⊤ : Subgroup (G E Ω)) → QZ l) ⟨u', hu'⟩
    have h5 : ψ ⟨u, hu2⟩ = u' := by
      apply hemb.injective
      rw [hψ]
      exact hu.symm
    exact congrArg (fun s => (w : (⊤ : Subgroup (G E Ω)) → QZ l) ⟨s, Subgroup.mem_top s⟩) h5)
  refine ⟨z, ⟨_, hz''⟩, hz.symm, ?_, fun σ => ?_⟩
  · rw [LinearEquiv.trans_apply, hx, hcomp]
  · change (w : (⊤ : Subgroup (G E Ω)) → QZ l) ⟨ψ ⟨galEmb k E Ω σ, _⟩, Subgroup.mem_top _⟩ = _
    rw [← hw2 σ]
    have h5 : ψ ⟨galEmb k E Ω σ, galEmb_mem k E Ω σ⟩ = σ := hemb.injective (hψ _)
    exact congrArg (fun s => (w : (⊤ : Subgroup (G E Ω)) → QZ l) ⟨s, Subgroup.mem_top s⟩) h5
end UpperTheory.V.Base
