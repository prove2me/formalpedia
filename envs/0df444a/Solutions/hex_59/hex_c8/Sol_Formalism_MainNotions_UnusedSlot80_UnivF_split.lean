-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivF.split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:03:41.387676+00:00
-- url     : https://prove2.me/submissions/9d5c5b88-10b9-4a57-a7bc-46f3da4f0e15

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_0b.hex_bc.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_adapted
import Theorems.hex_b1.hex_66.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_toLL_inj
import Theorems.hex_4a.hex_92.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_clear
import Theorems.hex_30.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_mem_of_smul
import Theorems.hex_a3.hex_32.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_toLL_mem_span
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_40.hex_cc.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_clear
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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



set_option autoImplicit false
noncomputable section
open Module Submodule
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
variable {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
variable (LL : Type*) [Field LL] [Algebra O LL] [IsFractionRing O LL]
variable {LL}
variable (LL)
namespace Formalism.MainNotions.UnusedSlot80.UnivF
theorem _root_.solution (d : ℕ) (U V : Submodule LL (Fin d → LL)) :
    ∃ (d' : ℕ) (g : Basis (Fin d') O (Fin d → O)) (R : Finset (Fin d')),
      R.card + finrank LL U ≤ d + finrank LL V ∧
      (∀ k ∉ R, toLL LL d (g k) ∈ U) ∧
      V ≤ span LL ((fun k => toLL LL d (g k)) '' (R : Set (Fin d'))) := by
  classical
  let ι := toLL (O := O) LL d

  let N1 : Submodule O (Fin d → O) := (U.restrictScalars O).comap ι
  have hN1 : Sat N1 := by
    intro a x ha hx
    have h1 : ι (a • x) ∈ U := hx
    rw [map_smul] at h1
    exact mem_of_smul U ha h1
  obtain ⟨e, S1, hS1⟩ := adapted (Pi.basisFun O (Fin d)) N1 hN1
  set s1 : Set (Fin d) := (S1 : Set (Fin d)) with hs1
  let XC : Submodule LL (Fin d → LL) := span LL (ι '' (e '' s1))
  let X2 : Submodule LL (Fin d → LL) := span LL (ι '' (e '' s1ᶜ))
  have hliO : LinearIndependent O (ι ∘ e) :=
    e.linearIndependent.map' ι (LinearMap.ker_eq_bot.2 (toLL_inj LL d))
  have hli : LinearIndependent LL (ι ∘ e) := (LinearIndependent.iff_fractionRing O LL).1 hliO
  have hdisj : Disjoint XC X2 := by
    have := hli.disjoint_span_image (s := s1) (t := s1ᶜ) disjoint_compl_right
    simpa only [Set.image_comp] using this

  have hint : ∀ z : Fin d → O, ι z ∈ XC ⊔ X2 := by
    intro z
    have hz : z ∈ span O (e '' s1 ∪ e '' s1ᶜ) := by
      rw [← Set.image_union, Set.union_compl_self, Set.image_univ, e.span_eq]
      exact Submodule.mem_top
    have := toLL_mem_span (LL := LL) hz
    rwa [Set.image_union, Submodule.span_union] at this
  have htop : ∀ y, y ∈ XC ⊔ X2 := by
    intro y
    obtain ⟨a, z, ha, hz⟩ := clear (O := O) LL d y
    exact mem_of_smul _ ha (hz ▸ hint z)

  have hXC_U : XC ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have : e k ∈ N1 := by rw [hS1]; exact Submodule.subset_span ⟨k, hk, rfl⟩
    exact this
  have hU_XC : U ≤ XC := by
    intro u hu
    obtain ⟨a, z, ha, hz⟩ := clear (O := O) LL d u
    have hzN : z ∈ N1 := by
      show ι z ∈ U
      rw [hz]; exact U.smul_of_tower_mem a hu
    rw [hS1] at hzN
    exact mem_of_smul _ ha (hz ▸ toLL_mem_span (LL := LL) hzN)

  have hliS : LinearIndependent O (fun k : ↥S1 => e k) :=
    e.linearIndependent.comp (fun k : ↥S1 => (k : Fin d)) Subtype.val_injective
  have hrangeS : span O (Set.range fun k : ↥S1 => e k) = N1 := by
    rw [hS1]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
  let bC : Basis ↥S1 O ↥N1 := (Basis.span hliS).map (LinearEquiv.ofEq _ _ hrangeS)

  let N2 : Submodule O ↥N1 := ((V ⊔ X2).restrictScalars O).comap (ι.comp N1.subtype)
  have hN2 : Sat N2 := by
    intro a x ha hx
    have h1 : ι ((a • x : ↥N1) : Fin d → O) ∈ V ⊔ X2 := hx
    rw [Submodule.coe_smul, map_smul] at h1
    exact mem_of_smul _ ha h1
  obtain ⟨f, S2, hS2⟩ := adapted bC N2 hN2
  have hfN1 : ∀ i, ((f i : ↥N1) : Fin d → O) ∈ N1 := fun i => (f i).2

  let G : ↥S1 ⊕ {k // k ∉ S1} → (Fin d → O) :=
    Sum.elim (fun i => ((f i : ↥N1) : Fin d → O)) (fun k => e k)
  have hspanf : ∀ x ∈ N1, x ∈ span O (Set.range fun i => ((f i : ↥N1) : Fin d → O)) := by
    intro x hx
    have h := Submodule.mem_map_of_mem (f := N1.subtype) (f.mem_span ⟨x, hx⟩)
    rw [Submodule.map_span, ← Set.range_comp] at h
    exact h
  have hGli : LinearIndependent O G := by
    refine LinearIndependent.sum_type (f.linearIndependent.map' N1.subtype (N1.ker_subtype))
      (e.linearIndependent.comp (fun k : {k // k ∉ S1} => (k : Fin d)) Subtype.val_injective) ?_
    have h1 : span O (Set.range fun i => ((f i : ↥N1) : Fin d → O)) ≤ span O (e '' s1) := by
      rw [Submodule.span_le, ← hS1]
      rintro _ ⟨i, rfl⟩
      exact (f i).2
    have h2 : span O (Set.range fun k : {k // k ∉ S1} => e k) = span O (e '' s1ᶜ) := by
      congr 1
      ext x
      constructor
      · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨k, hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
    rw [h2]
    exact (e.linearIndependent.disjoint_span_image disjoint_compl_right).mono_left h1
  have hGsp : ⊤ ≤ span O (Set.range G) := by
    rw [← e.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ∈ S1
    · have hek : e k ∈ N1 := by rw [hS1]; exact Submodule.subset_span ⟨k, hk, rfl⟩
      refine Submodule.span_mono ?_ (hspanf _ hek)
      rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
    · exact Submodule.subset_span ⟨Sum.inr ⟨k, hk⟩, rfl⟩
  let g0 : Basis (↥S1 ⊕ {k // k ∉ S1}) O (Fin d → O) := Basis.mk hGli hGsp
  have hg0 : ∀ x, g0 x = G x := fun x => Basis.mk_apply hGli hGsp x
  let eq := Fintype.equivFin (↥S1 ⊕ {k // k ∉ S1})
  let g : Basis (Fin (Fintype.card (↥S1 ⊕ {k // k ∉ S1}))) O (Fin d → O) := g0.reindex eq
  have hg : ∀ k, g k = G (eq.symm k) := fun k => by
    simp only [g, Basis.reindex_apply, hg0]
  let R0 : Finset (↥S1 ⊕ {k // k ∉ S1}) :=
    Finset.univ.filter fun x => Sum.elim (fun i => i ∈ S2) (fun _ => True) x
  let R : Finset (Fin (Fintype.card (↥S1 ⊕ {k // k ∉ S1}))) := R0.map eq.toEmbedding
  have hR : ∀ k, k ∈ R ↔ eq.symm k ∈ R0 := by
    intro k
    simp only [R, Finset.mem_map_equiv]
  refine ⟨_, g, R, ?_, ?_, ?_⟩
  ·
    have hRc : R.card ≤ S2.card + (d - S1.card) := by
      have hsub : R0 ⊆ S2.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
        intro x hx
        rcases x with i | k
        · simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl] at hx
          exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ hx)
        · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_univ _))
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_map, Finset.card_map, Finset.card_univ] at hcard
      have hc2 : Fintype.card {k // k ∉ S1} = d - S1.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
      rw [Finset.card_map]
      omega
    have hU : finrank LL U ≤ S1.card := by
      have hUe : U = XC := le_antisymm hU_XC hXC_U
      have : XC = span LL (Set.range fun k : ↥S1 => ι (e k)) := by
        show span LL (ι '' (e '' s1)) = _
        congr 1
        ext x
        constructor
        · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
        · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨e k, ⟨k, hk, rfl⟩, rfl⟩
      rw [hUe, this]
      exact (finrank_range_le_card (R := LL) _).trans (by simp)
    have hS2 : S2.card ≤ finrank LL V := by
      let A : Submodule LL (Fin d → LL) := (V ⊔ X2) ⊓ XC
      have hfam : LinearIndependent LL (fun i : ↥S2 => ι ((f i : ↥N1) : Fin d → O)) := by
        have h0 : LinearIndependent O (fun i : ↥S2 => ι ((f i : ↥N1) : Fin d → O)) := by
          have := (f.linearIndependent.map' N1.subtype (N1.ker_subtype)).map' ι
            (LinearMap.ker_eq_bot.2 (toLL_inj LL d))
          exact this.comp (fun i : ↥S2 => (i : ↥S1)) Subtype.val_injective
        exact (LinearIndependent.iff_fractionRing O LL).1 h0
      have hle : span LL (Set.range fun i : ↥S2 => ι ((f i : ↥N1) : Fin d → O)) ≤ A := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨i, hi⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · have : (f i : ↥N1) ∈ N2 := by rw [hS2]; exact Submodule.subset_span ⟨i, hi, rfl⟩
          exact this
        · have : ((f i : ↥N1) : Fin d → O) ∈ span O (e '' s1) := hS1 ▸ (f i).2
          exact toLL_mem_span (LL := LL) this
      have h1 := (finrank_span_eq_card hfam).symm.le.trans (Submodule.finrank_mono hle)
      rw [Fintype.card_coe] at h1
      have hA : finrank LL A ≤ finrank LL V := by
        have hAX : A ⊓ X2 = ⊥ := by
          refine eq_bot_iff.2 fun x hx => ?_
          exact (Submodule.disjoint_def.1 hdisj) x hx.1.2 hx.2
        have e1 := Submodule.finrank_sup_add_finrank_inf_eq A X2
        rw [hAX, finrank_bot, add_zero] at e1
        have e2 : finrank LL ↥(A ⊔ X2) ≤ finrank LL ↥(V ⊔ X2) :=
          Submodule.finrank_mono (sup_le inf_le_left le_sup_right)
        have e3 := Submodule.finrank_add_le_finrank_add_finrank V X2
        omega
      omega
    have hS1d : S1.card ≤ d := by simpa using Finset.card_le_univ S1
    omega
  ·
    intro k hk
    rw [hR] at hk
    rw [hg]
    rcases hx : eq.symm k with i | j
    · have : ((f i : ↥N1) : Fin d → O) ∈ N1 := (f i).2
      exact this
    · exfalso
      apply hk
      rw [hx]
      simp [R0]
  ·
    set P := span LL ((fun k => toLL LL d (g k)) '' (R : Set (Fin _))) with hP
    have hinl : ∀ i ∈ S2, ι ((f i : ↥N1) : Fin d → O) ∈ P := by
      intro i hi
      refine Submodule.subset_span ⟨eq (Sum.inl i), ?_, ?_⟩
      · show eq (Sum.inl i) ∈ R
        rw [hR, Equiv.symm_apply_apply]
        simp [R0, hi]
      · show ι (g (eq (Sum.inl i))) = _
        rw [hg, Equiv.symm_apply_apply]
        rfl
    have hinr : ∀ k (hk : k ∉ S1), ι (e k) ∈ P := by
      intro k hk
      refine Submodule.subset_span ⟨eq (Sum.inr ⟨k, hk⟩), ?_, ?_⟩
      · show eq (Sum.inr ⟨k, hk⟩) ∈ R
        rw [hR, Equiv.symm_apply_apply]
        simp [R0]
      · show ι (g (eq (Sum.inr ⟨k, hk⟩))) = _
        rw [hg, Equiv.symm_apply_apply]
        rfl
    have hX2P : X2 ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact hinr k hk
    intro v hv
    obtain ⟨y, hy, x2, hx2, rfl⟩ := Submodule.mem_sup.1 (htop v)
    refine P.add_mem ?_ (hX2P hx2)
    obtain ⟨a, z, ha, hz⟩ := clear (O := O) LL d y
    have hzN1 : z ∈ N1 := by
      show ι z ∈ U
      rw [hz]; exact U.smul_of_tower_mem a (hXC_U hy)
    have hyV : y ∈ V ⊔ X2 := by
      have : y = (y + x2) - x2 := by abel
      rw [this]
      exact (V ⊔ X2).sub_mem (Submodule.mem_sup_left hv) (Submodule.mem_sup_right hx2)
    have hzN2 : (⟨z, hzN1⟩ : ↥N1) ∈ N2 := by
      show ι z ∈ V ⊔ X2
      rw [hz]; exact (V ⊔ X2).smul_of_tower_mem a hyV
    rw [hS2] at hzN2
    have hzs : z ∈ span O ((fun i => ((f i : ↥N1) : Fin d → O)) '' (S2 : Set ↥S1)) := by
      have h := Submodule.mem_map_of_mem (f := N1.subtype) hzN2
      rw [Submodule.map_span, ← Set.image_comp] at h
      exact h
    have hzP : ι z ∈ P := by
      have h := toLL_mem_span (LL := LL) hzs
      refine Submodule.span_le.2 ?_ h
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact hinl i hi
    exact mem_of_smul P ha (hz ▸ hzP)
end Formalism.MainNotions.UnusedSlot80.UnivF
