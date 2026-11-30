-- Prove2me | solution 1 for UpperTheory.V.Chr.eigLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:38:40.347137+00:00
-- url     : https://prove2.me/submissions/87d555c2-655e-40a8-b49a-8d471c63b8f3

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_de.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_KerFin
import Definitions.hex_e9.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_KerIdx
import Definitions.hex_2d.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_H0LocalCardBoundedOfClsKerLeKer
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_40.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_SelTwist
import Definitions.hex_09.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_SelDown
import Definitions.hex_94.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_CokerAb
import Definitions.hex_41.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ContTw
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_4b.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_QoFacts
import Definitions.hex_b6.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_RelIndexInfDvd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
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
import Theorems.hex_df.hex_1d.Thm_UpperTheory_V_Base_cokerAb
import Theorems.hex_29.hex_ed.Thm_UpperTheory_V_Base_contTw
import Theorems.hex_39.hex_b6.Thm_UpperTheory_V_Base_places
import Theorems.hex_1e.hex_61.Thm_UpperTheory_V_Base_qoFacts
import Theorems.hex_20.hex_d2.Thm_UpperTheory_V_Base_selDown
import Theorems.hex_13.hex_b3.Thm_UpperTheory_V_Base_selTwist
import Theorems.hex_af.hex_38.Thm_UpperTheory_V_Chr_H0_local_card_bounded_of_cls_ker_le_ker
import Theorems.hex_9f.hex_e8.Thm_UpperTheory_V_Chr_clsFacts
import Theorems.hex_20.hex_93.Thm_UpperTheory_V_Chr_kerFin
import Theorems.hex_e8.hex_2a.Thm_UpperTheory_V_Chr_kerIdx
import Theorems.hex_bd.hex_bf.Thm_UpperTheory_V_Chr_placesQ
import Theorems.hex_52.hex_89.Thm_UpperTheory_V_Chr_tw_apply
import Theorems.hex_3b.hex_e8.Thm_UpperTheory_V_LDataCardLeFinrank_contTw
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
private theorem relIndex_inf_dvd {G : Type} [Group G] (U' U D : Subgroup G) [U'.Normal] :
    (U' ⊓ D).relIndex (U ⊓ D) ∣ U'.relIndex U := by
  have e : (U' ⊓ D).relIndex (U ⊓ D) = U'.relIndex (U ⊓ D) := by
    unfold Subgroup.relIndex
    congr 1
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    exact ⟨fun h => h.1, fun h => ⟨h, x.2.2⟩⟩
  rw [e]
  have k : ∀ K : Subgroup G, U'.relIndex K = Nat.card (K.map (QuotientGroup.mk' U')) := fun K => by
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  rw [k, k]
  exact Subgroup.card_dvd_of_le (Subgroup.map_mono inf_le_left)
private theorem comm_inf {G : Type} [Group G] (U' D : Subgroup G) (h : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ U') :
    ∀ a ∈ ⊤ ⊓ D, ∀ b ∈ ⊤ ⊓ D, a * b * a⁻¹ * b⁻¹ ∈ U' ⊓ D := fun a ha b hb =>
  ⟨h a b, D.mul_mem (D.mul_mem (D.mul_mem ha.2 hb.2) (D.inv_mem ha.2)) (D.inv_mem hb.2)⟩
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr
namespace UpperTheory.V.Chr
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (e : ℕ) (ψ : G ℚ Ω →* Oˣ), e ≠ 0 → levH ℚ Ω H ≤ ψ.ker →
          eigL l e (levH ℚ Ω H) ψ ≤ V l e ψ + (loss l N H.index e : ℕ∞) * eO l O := by
  intro Ω _ _ _ N _ H l hl O _ _ _ _ _ e ψ he hψ
  haveI : IsGalois ℚ Ω := IsAlgClosure.isGalois ℚ Ω
  obtain ⟨hopen, -, -, -, hine⟩ := clsFacts ℚ Ω N
  obtain ⟨hex, hN, hconj⟩ := placesQ Ω
  have hk : (cls ℚ Ω N).ker ≤ levH ℚ Ω H := fun g hg => by
    show cls ℚ Ω N g ∈ H
    rw [MonoidHom.mem_ker.1 hg]
    exact H.one_mem
  have hUo : IsOpen (levH ℚ Ω H : Set (G ℚ Ω)) := Subgroup.isOpen_mono hk hopen
  have hψi : levH ℚ Ω H ≤ (ψ⁻¹).ker := fun g hg => by
    rw [MonoidHom.mem_ker, MonoidHom.inv_apply, MonoidHom.mem_ker.1 (hψ hg), inv_one]
  have hc : ContAction (rho l e ψ) := (contTw ℚ Ω l).2.2 O ψ⁻¹ _ (Subgroup.isOpen_mono hψi hUo)
  have hcomm : ∀ a b : G ℚ Ω, a * b * a⁻¹ * b⁻¹ ∈ levH ℚ Ω H := fun a b => by
    show cls ℚ Ω N _ ∈ H
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
    exact H.one_mem
  have hn : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hdvd : (levH ℚ Ω H).relIndex ⊤ ∣ H.index := by
    rw [Subgroup.relIndex_top_right, levH, Subgroup.index_comap]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  obtain ⟨hb1, hb2⟩ := H0_local_card_bounded_of_cls_ker_le_ker Ω l O N e ψ he (hk.trans hψ)
  obtain ⟨A₀, hA₀⟩ := hex l hl.out
  have hA : ∀ p : N.primeFactors, ∃ A : ValuationSubring Ω, ¬ A.valuation (l : Ω) < 1 ∧
      ∀ A' : ValuationSubring Ω, A'.valuation ((p : ℕ) : Ω) < 1 → ¬ A'.valuation (l : Ω) < 1 →
        ∃ u : G ℚ Ω, ∀ x ∈ Ine (F := ℚ) A', u⁻¹ * x * u ∈ Ine (F := ℚ) A := by
    intro p
    by_cases h : ∃ A : ValuationSubring Ω, A.valuation ((p : ℕ) : Ω) < 1 ∧ ¬ A.valuation (l : Ω) < 1
    · obtain ⟨A, h1, h2⟩ := h
      exact ⟨A, h2, fun A' h3 _ =>
        (hconj p A' A (Nat.prime_of_mem_primeFactors p.2) h3 h1).imp fun _ hu => hu.2⟩
    · exact ⟨⊤, ((places ℚ Ω l ⊤).2.1 rfl).2, fun A' h3 h4 => absurd ⟨A', h3, h4⟩ h⟩
  choose A hAl hAc using hA
  have hID : ∀ B : ValuationSubring Ω, Ine (F := ℚ) B ≤ Dec (F := ℚ) B := fun _ _ h => h.1
  let D : Option N.primeFactors → Subgroup (G ℚ Ω) := fun i => i.elim (Dec (F := ℚ) A₀) fun p => Ine (F := ℚ) (A p)
  have h1 := selDown O _ _ (rho l e ψ) (levH ℚ Ω H) ⊤ le_top _ (conjStable_shaFam ℚ Ω l) _ D
    (by
      rintro (_ | p)
      · exact Or.inl ⟨A₀, hA₀, rfl⟩
      · exact Or.inr ⟨A p, rfl⟩)
    (by
      have hd : ∀ B : ValuationSubring Ω, B.valuation (l : Ω) < 1 →
          ∃ u : G ℚ Ω, ∀ x ∈ Dec (F := ℚ) B, u⁻¹ * x * u ∈ D none := fun B hB =>
        (hconj l B A₀ hl.out hB hA₀).imp fun _ hu => hu.1
      rintro _ (⟨B, hB, rfl⟩ | ⟨B, rfl⟩)
      · obtain ⟨u, hu⟩ := hd B hB
        exact Or.inr ⟨none, u, trivial, fun x hx => hu x hx.2⟩
      · by_cases hB : B.valuation (l : Ω) < 1
        · obtain ⟨u, hu⟩ := hd B hB
          exact Or.inr ⟨none, u, trivial, fun x hx => hu x (hID B hx.2)⟩
        · by_cases hB' : B.valuation (N : Ω) < 1
          · obtain ⟨p, hp, hp'⟩ := (hN B N (NeZero.ne N)).1 hB'
            obtain ⟨u, hu⟩ := hAc ⟨p, hp⟩ B hp' hB
            exact Or.inr ⟨some ⟨p, hp⟩, u, trivial, fun x hx => hu x hx.2⟩
          · exact Or.inl (inf_le_right.trans ((hine B hB').trans hk)))
  have h2 := (selTwist O _ _ (twist₂ l (chiO ℚ Ω l O ^ (-(e : ℤ)))) (rho l e ψ) ψ (tw_apply l e ψ) (levH ℚ Ω H)
    (fun u hu => hψ hu) _ (conjStable_shaFam ℚ Ω l)).2 ⊤ 1
  rw [mul_one] at h2
  have h3 := cokerAb O _ _ (rho l e ψ) hc (qoFacts l O).1 (fun g => ⟨_, fun _ => rfl⟩) (levH ℚ Ω H) ⊤ le_top
    isClosed_univ (hUo.preimage continuous_subtype_val) fun a _ b _ => hcomm a b
  have h3' := h3.trans (mul_le_mul' (pow_le_pow_left' (Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)) 2) hb2)
  have h4 := (kerIdx l O _ _ hc _ _ (inf_le_inf_right (D none) (le_top : levH ℚ Ω H ≤ ⊤)) (comm_inf _ _ hcomm) _ hn
    ((relIndex_inf_dvd _ _ _).trans hdvd)).trans (mul_le_mul' le_rfl (hb1 A₀ _ hA₀ (le_inf le_top (hID A₀))))
  have h5 : ∀ p : N.primeFactors, _ := fun p =>
    kerFin l O _ _ hc _ _ (inf_le_inf_right (D (some p)) (le_top : levH ℚ Ω H ≤ ⊤)) (fun g hg => by
      have e1 : chiO ℚ Ω l O g = 1 := by
        have := MonoidHom.mem_ker.1 ((places ℚ Ω l (A p)).2.2.2 (hAl p) hg.2)
        rw [chiO, MonoidHom.comp_apply, this, map_one]
      rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.mem_ker.1 (hψi hg.1), one_mul]
      show chiO ℚ Ω l O g ^ (-(e : ℤ)) = 1
      rw [e1, one_zpow]) (comm_inf _ _ hcomm) _ hn ((relIndex_inf_dvd _ _ _).trans hdvd)
  rw [Fintype.sum_option] at h1
  have h6 := (Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => h5 p).trans_eq (Finset.sum_const _)
  refine (h2.le.trans (h1.trans (add_le_add (add_le_add le_rfl (add_le_add h4 h6)) h3'))).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, loss, add_assoc]
  congr 1
  push_cast
  ring
end UpperTheory.V.Chr
