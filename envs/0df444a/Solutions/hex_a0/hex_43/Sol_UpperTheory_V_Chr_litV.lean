-- Prove2me | solution 1 for UpperTheory.V.Chr.litV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:51:49.75007+00:00
-- url     : https://prove2.me/submissions/8d544818-ab36-4ca1-886d-bec1ad33b1c8

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaInfl
import Definitions.hex_4d.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_InfUnram
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_a4.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_KerResSmul
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_59.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaAbsTop
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_39.hex_b6.Thm_UpperTheory_V_Base_places
import Theorems.hex_e2.hex_ee.Thm_UpperTheory_V_LDataCardLeFinrank_infUnram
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr
private theorem resH1_comp {R : Type} [CommRing R] {G H K : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K] {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] (ρ : Representation R G M) (φ : H →* G) (ψ : K →* H) (hφ : Continuous φ) (hψ : Continuous ψ) (x : H1 ρ) :
    resH1 ρ (φ.comp ψ) (hφ.comp hψ) x = resH1 (ρ.comp φ) ψ hψ (resH1 ρ φ hφ x) := by
  unfold resH1 H1 at *
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    simp only [Submodule.mapQ_apply]
    rfl
private theorem resU_eq_resH1_inclusion {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] (ρ : Representation R G M) (U' U : Subgroup G) (h : U' ≤ U) (hc : Continuous (Subgroup.inclusion h)) (x : H1U ρ U) :
    resU ρ h x = resH1 (ρ.comp U.subtype) (Subgroup.inclusion h) hc x := by
  unfold resU pairH1DecompositionMap resH1 H1U H1 at *
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    simp only [Submodule.mapQ_apply]
    rfl
private theorem resH1_subtype_whole_bijective {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] (ρ : Representation R G M) (hc : Continuous (⊤ : Subgroup G).subtype) :
    Function.Bijective (resH1 ρ (⊤ : Subgroup G).subtype hc) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    unfold resH1 H1 at *
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hx
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      obtain ⟨m, hm⟩ := hx
      refine ⟨m, ?_⟩
      funext g
      have hg := congrFun hm ⟨g, Subgroup.mem_top g⟩
      simpa [d0, restrictCocycles1] using hg
  · intro y
    unfold resH1 H1 at *
    induction y using Submodule.Quotient.induction_on with
    | H w =>
      have hw := w.2
      unfold Z1 at hw
      obtain ⟨hwc, hwz⟩ := hw
      have hz : (fun g : G => w.1 ⟨g, Subgroup.mem_top g⟩) ∈ Z1 ρ := by
        unfold Z1
        refine ⟨hwc.comp (Continuous.subtype_mk continuous_id _), ?_⟩
        intro g h
        exact hwz ⟨g, Subgroup.mem_top g⟩ ⟨h, Subgroup.mem_top h⟩
      refine ⟨Submodule.Quotient.mk ⟨_, hz⟩, ?_⟩
      rw [Submodule.mapQ_apply]
      rfl
private theorem H1U_bot_eq_zero {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] (ρ : Representation R G M) (x : H1U ρ ⊥) : x = 0 := by
  unfold H1U H1 at *
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    have hz0 := z.2
    unfold Z1 at hz0
    obtain ⟨-, hz⟩ := hz0
    refine ⟨0, ?_⟩
    funext g
    have hg : g = 1 := Subsingleton.elim _ _
    have h1 := hz 1 1
    simp only [mul_one, map_one, Module.End.one_apply, left_eq_add] at h1
    subst hg
    simp [d0, h1]
private theorem H1U_zpowers_involution_eq_zero_of_two_unit {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] (ρ : Representation R G M) (c : G) (hc : c * c = 1) (u : R) (hu : 2 * u = 1) (x : H1U ρ (Subgroup.zpowers c)) : x = 0 := by
  unfold H1U H1 at *
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    have hz0 := z.2
    unfold Z1 at hz0
    obtain ⟨-, hz⟩ := hz0
    set cc : Subgroup.zpowers c := ⟨c, Subgroup.mem_zpowers c⟩ with hcc_def
    have hcc : cc * cc = 1 := Subtype.ext hc
    have h1 : z.1 1 = 0 := by
      have := hz 1 1
      simpa using this
    have h2 : ρ c (z.1 cc) = - z.1 cc := by
      have := hz cc cc
      rw [hcc, h1] at this
      exact (neg_eq_of_add_eq_zero_right this.symm).symm
    refine ⟨-(u • z.1 cc), ?_⟩
    funext g
    have hg : g = 1 ∨ g = cc := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 g.2
      have hc2 : c ^ (2 : ℤ) = 1 := by rw [zpow_two, hc]
      rw [zpow_eq_zpow_emod k hc2] at hk
      rcases Int.emod_two_eq k with h | h
      · left; apply Subtype.ext; rw [← hk, h]; simp
      · right; apply Subtype.ext; rw [← hk, h]; simp [hcc_def]
    rcases hg with rfl | rfl
    · simp [d0, h1]
    · simp [d0]
      rw [show ((cc : G)) = c from rfl, h2, smul_neg, neg_neg, ← two_smul R (u • z.1 cc), smul_smul, hu, one_smul]
private theorem exists_half_of_padicInt_algebra_of_ne_two (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (hl : l ≠ 2) : ∃ u : O, 2 * u = 1 := by
  have h2 : IsUnit (2 : ℤ_[l]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
    have h' : ‖((2 : ℤ) : ℤ_[l])‖ < 1 := by simpa using h
    rw [PadicInt.norm_int_lt_one_iff_dvd] at h'
    have : l ∣ 2 := by exact_mod_cast h'
    exact hl ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  obtain ⟨u, hu⟩ := (h2.map (algebraMap ℤ_[l] O)).exists_right_inv
  rw [map_ofNat] at hu
  exact ⟨u, hu⟩
private theorem resU_resH1_whole_eq_resH1_subtype {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] (ρ : Representation R G M) (D : Subgroup G) (hD : D ≤ ⊤) (x : H1 ρ) :
    resU ρ hD (resH1 ρ (⊤ : Subgroup G).subtype continuous_subtype_val x) = resH1 ρ D.subtype continuous_subtype_val x := by
  rw [resU_eq_resH1_inclusion ρ D ⊤ hD (continuous_subtype_val.subtype_mk _)]
  exact (resH1_comp ρ (⊤ : Subgroup G).subtype (Subgroup.inclusion hD) continuous_subtype_val _ x).symm
private theorem valuation_natCast_lt_one_iff_mem_above {k Ω : Type} [Field k] [NumberField k] [Field Ω] [Algebra k Ω] (n : ℕ) (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 k)) (hA : IsPlaceOver A v) :
    A.valuation (n : Ω) < 1 ↔ v ∈ Above k n := by
  unfold IsPlaceOver at hA
  have h := hA (n : 𝓞 k)
  simp only [map_natCast] at h
  unfold Above
  exact h
private theorem not_valuation_lt_one_of_whole_valuationSubring {Ω : Type} [Field Ω] (x : Ω) (hx : x ≠ 0) : ¬ (⊤ : ValuationSubring Ω).valuation x < 1 := by
  intro hlt
  have h1 : (⊤ : ValuationSubring Ω).valuation x⁻¹ ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 trivial
  rw [map_inv₀] at h1
  have h0 : (⊤ : ValuationSubring Ω).valuation x ≠ 0 := by simpa using hx
  exact absurd hlt (not_lt.2 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h1))
private theorem resH1_whole_mem_locSel_shaFam_iff_mem_shaAbs (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul O M] (ρ : Representation O (G k Ω) M) (n : ℕ) (hn : n ≠ 0) (x : H1 ρ) :
    resH1 ρ (⊤ : Subgroup (G k Ω)).subtype continuous_subtype_val x ∈ LocSel ρ ⊤ (shaFam k Ω n) ↔ x ∈ UpperTheory.V.LDataCardLeFinrank.ShaAbs ρ (Above k n) := by
  unfold LocSel shaFam UpperTheory.V.LDataCardLeFinrank.ShaAbs
  simp only [Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker, resU_resH1_whole_eq_resH1_subtype]
  have hcongr : ∀ D D' : Subgroup (G k Ω), D = D' →
      (resH1 ρ D.subtype continuous_subtype_val x = 0 ↔ resH1 ρ D'.subtype continuous_subtype_val x = 0) := by
    rintro D D' rfl
    rfl
  have hbot : ∀ D : Subgroup (G k Ω), D = ⊥ → resH1 ρ D.subtype continuous_subtype_val x = 0 := by
    rintro D rfl
    exact H1U_bot_eq_zero ρ _
  have hine : ∀ A : ValuationSubring Ω, resH1 ρ (Dec A).subtype continuous_subtype_val x = 0 →
      resH1 ρ (Ine (F := k) A).subtype continuous_subtype_val x = 0 := by
    intro A h
    have hle : Ine (F := k) A ≤ Dec A := fun g hg => hg.1
    have := resH1_comp ρ (Dec A).subtype (Subgroup.inclusion hle) continuous_subtype_val (continuous_subtype_val.subtype_mk _) x
    rw [h, map_zero] at this
    exact this
  have hn' : ((n : Ω)) ≠ 0 := by
    have h0 : algebraMap k Ω (n : k) ≠ 0 := (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn)
    simpa using h0
  constructor
  · intro h
    refine ⟨fun v hv A hA => ?_, fun v hv A hA => ?_⟩
    · exact (hcongr _ _ (top_inf_eq _)).1 (h (Dec A) (Or.inl ⟨A, (valuation_natCast_lt_one_iff_mem_above n A v hA).2 hv, rfl⟩))
    · exact (hcongr _ _ (top_inf_eq _)).1 (h (Ine (F := k) A) (Or.inr ⟨A, rfl⟩))
  · rintro ⟨h1, h2⟩ D (⟨A, hA, rfl⟩ | ⟨A, rfl⟩)
    · refine (hcongr _ _ (top_inf_eq _)).2 ?_
      have hAt : A ≠ ⊤ := by
        rintro rfl
        exact not_valuation_lt_one_of_whole_valuationSubring _ hn' hA
      obtain ⟨v, hv⟩ := (places k Ω 2 A).1 hAt
      exact h1 v ((valuation_natCast_lt_one_iff_mem_above n A v hv).1 hA) A hv
    · refine (hcongr _ _ (top_inf_eq _)).2 ?_
      by_cases hAt : A = ⊤
      · exact hbot _ ((places k Ω 2 A).2.1 hAt).1
      · obtain ⟨v, hv⟩ := (places k Ω 2 A).1 hAt
        by_cases hvn : v ∈ Above k n
        · exact hine A (h1 v hvn A hv)
        · exact h2 v hvn A hv
private theorem length_locSel_whole_shaFam_eq_length_shaAbs (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul O M] (ρ : Representation O (G k Ω) M) (n : ℕ) (hn : n ≠ 0) :
    Module.length O (LocSel ρ ⊤ (shaFam k Ω n)) = Module.length O (UpperTheory.V.LDataCardLeFinrank.ShaAbs ρ (Above k n)) := by
  let E := LinearEquiv.ofBijective (resH1 ρ (⊤ : Subgroup (G k Ω)).subtype continuous_subtype_val) (resH1_subtype_whole_bijective ρ _)
  have hE : LocSel ρ ⊤ (shaFam k Ω n) = (UpperTheory.V.LDataCardLeFinrank.ShaAbs ρ (Above k n)).map (E : H1 ρ →ₗ[O] H1U ρ ⊤) := by
    ext y
    obtain ⟨x, rfl⟩ := E.surjective y
    constructor
    · intro hy
      exact ⟨x, (resH1_whole_mem_locSel_shaFam_iff_mem_shaAbs k Ω O M ρ n hn x).1 hy, rfl⟩
    · rintro ⟨x', hx', hxx⟩
      have hx : x' = x := E.injective hxx
      subst hx
      exact (resH1_whole_mem_locSel_shaFam_iff_mem_shaAbs k Ω O M ρ n hn x').2 hx'
  rw [hE]
  exact ((Submodule.equivMapOfInjective _ E.injective _).length_eq).symm
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr
namespace UpperTheory.V.Chr
theorem _root_.solution :
    ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (e : ℕ) (ψ : G k Ω →* Oˣ),
          (∀ (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 k))) (A : S → ValuationSubring Ω), n ≠ 0 → (S : Set (HeightOneSpectrum (𝓞 k))) = Above k n →
            (∀ v, IsPlaceOver (A v) v.1) → ∀ θ : GS Ω (S : Set (HeightOneSpectrum (𝓞 k))) →* Oˣ, θ.comp (toGS Ω _) = (Psi l e ψ)⁻¹ →
            ContAction (twist₂ l θ) → Module.length O (Sha1 (twist₂ l θ) (locFam S A) (continuous_locFam S A)) = VS l n e ψ) ∧
          (l ≠ 2 → ∀ c : G k Ω, c * c = 1 → Subsingleton (H1U (rho l e ψ) (Subgroup.zpowers c))) := by
  intro k Ω _ _ _ _ _ l _ O _ _ _ _ _ e ψ
  refine ⟨?_, ?_⟩
  · intro n S A hn hS hA θ hθ hc
    obtain ⟨hinj, -⟩ := UpperTheory.V.LDataCardLeFinrank.infUnram k Ω (S : Set (HeightOneSpectrum (𝓞 k))) O (QO l O) (twist₂ l θ) hc
    have hinfl := UpperTheory.V.LDataCardLeFinrank.shaInfl k Ω S A hA O (QO l O) (twist₂ l θ) hc
    rw [(Submodule.equivMapOfInjective _ hinj _).length_eq, hinfl]
    have hrep : (twist₂ l θ).comp (toGS Ω (S : Set (HeightOneSpectrum (𝓞 k)))) = twist₂ l (ψ⁻¹ * chiO k Ω l O ^ (-(e : ℤ))) := by
      show twist₂ l (θ.comp _) = _
      rw [hθ]
      unfold Psi
      rw [mul_inv_rev, zpow_neg]
    rw [hrep, hS]
    unfold VS ShaU rho
    exact (length_locSel_whole_shaFam_eq_length_shaAbs k Ω O (QO l O) _ n hn).symm
  · intro hl c hc
    obtain ⟨u, hu⟩ := exists_half_of_padicInt_algebra_of_ne_two l O hl
    exact ⟨fun x y => (H1U_zpowers_involution_eq_zero_of_two_unit _ c hc u hu x).trans (H1U_zpowers_involution_eq_zero_of_two_unit _ c hc u hu y).symm⟩
end UpperTheory.V.Chr
