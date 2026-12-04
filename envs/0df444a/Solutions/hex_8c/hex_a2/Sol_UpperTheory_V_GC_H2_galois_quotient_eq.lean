-- Prove2me | solution 1 for UpperTheory.V.GC.H2_galois_quotient_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:08:48.752799+00:00
-- url     : https://prove2.me/submissions/c34c6792-12fc-45f6-a434-e4da20a62933

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_4a.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_LevelS
import Definitions.hex_59.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_InflKer
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_TameEq
import Definitions.hex_eb.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_IsClosedOfClosedFiniteIndex
import Definitions.hex_64.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_PtTail
import Definitions.hex_02.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GlobEuler
import Definitions.hex_33.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_DecZhat
import Definitions.hex_09.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_QuotProf
import Definitions.hex_46.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2GaloisQuotientEq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_be.hex_86.Thm_GlobalTheory_Published_PoitouTateDuality_odd
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
import Theorems.hex_5d.hex_8c.Thm_ReciprocityTheory_Gal_continuous_locHom
import Theorems.hex_d0.hex_1b.Thm_ReciprocityTheory_Gal_continuous_toGS
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver
import Theorems.hex_f2.hex_95.Thm_ReciprocityTheory_Gal_isClosed_Dec
import Theorems.hex_19.hex_86.Thm_ReciprocityTheory_Gal_isClosed_Ine
import Theorems.hex_72.hex_20.Thm_ReciprocityTheory_Gal_isClosed_NS
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e1.hex_22.Thm_UpperTheory_V_AlgebraTools_totallyDisconnected_quot
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_9c.hex_39.Thm_UpperTheory_V_GC_H2_unramified_inflation
import Theorems.hex_27.hex_bb.Thm_UpperTheory_V_GC_decZhat
import Theorems.hex_bb.hex_dc.Thm_UpperTheory_V_GC_globEuler
import Theorems.hex_d4.hex_e6.Thm_UpperTheory_V_GC_inflKer
import Theorems.hex_a9.hex_df.Thm_UpperTheory_V_GC_levelS
import Theorems.hex_bf.hex_61.Thm_UpperTheory_V_GC_ptTail
import Theorems.hex_4f.hex_30.Thm_UpperTheory_V_GC_tameEq
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
section SlopeTestRemainingChoices
private theorem hg_rank {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) [Module.Finite k (LinearMap.ker f)] [Module.Finite k W] (U : Submodule k V) (U' : Submodule k W)
    (h : ∀ x ∈ U, f x ∈ U') :
    Module.Finite k V ∧ finrank k U ≤ finrank k (LinearMap.ker f) + finrank k U' := by
  haveI : Module.Finite k V := by
    haveI := Module.Finite.equiv f.quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker f)
  refine ⟨this, ?_⟩
  have e := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  have a : finrank k (LinearMap.range (f.domRestrict U)) ≤ finrank k U' := Submodule.finrank_mono (by
    rintro _ ⟨x, rfl⟩
    exact h x.1 x.2)
  have b : finrank k (LinearMap.ker (f.domRestrict U)) ≤ finrank k (LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  omega
private theorem hg_eqHom {k Γ Γ' M : Type} [Field k] [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ']
    [AddCommGroup M] [Module k M] (ρ : Representation k Γ' M) (t : Γ →* Γ') (ht : Continuous t) (D J : Subgroup Γ)
    [Module.Finite k (eqHom (ρ.comp t) D J)] :
    Module.Finite k (eqHom ρ (D.map t) (J.map t)) ∧
      finrank k (eqHom ρ (D.map t) (J.map t)) ≤ finrank k (eqHom (ρ.comp t) D J) := by
  let u : J → J.map t := fun j => ⟨t j.1, j.1, j.2, rfl⟩
  have hu : Continuous u := (ht.comp continuous_subtype_val).subtype_mk _
  let φ : eqHom ρ (D.map t) (J.map t) →ₗ[k] eqHom (ρ.comp t) D J :=
    { toFun := fun f => ⟨fun j => f.1 (u j), f.2.1.comp_continuous hu, fun a b => by
          rw [← f.2.2.1]
          exact congrArg f.1 (Subtype.ext (map_mul t a.1 b.1)),
        fun d hd j j' h => f.2.2.2 (t d) ⟨d, hd, rfl⟩ (u j) (u j') (by
          change t j'.1 = t d * t j.1 * (t d)⁻¹
          rw [h, map_mul, map_mul, map_inv])⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := by
    intro f g h
    refine Subtype.ext (funext ?_)
    rintro ⟨_, j, hj, rfl⟩
    exact congrFun (congrArg Subtype.val h) ⟨j, hj⟩
  exact ⟨Module.Finite.of_injective φ hφ, LinearMap.finrank_le_finrank_of_injective hφ⟩
private theorem hg_loc {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ)
    [Fact l.Prime] {v : HeightOneSpectrum (𝓞 F)} {A : ValuationSubring Ω} (hA : IsPlaceOver A v)
    (K : Subgroup (G F Ω)) [K.Normal] (hK : IsOpen (K : Set (G F Ω))) (hl : ¬ l ∣ K.index)
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] (π : Dec (F := F) A →* Γ) (hπ : Continuous π)
    (h1 : ∀ g : Dec (F := F) A, g.1 ∈ Ine (F := F) A ⊓ K → π g = 1)
    {k : Type} [Field k] [Finite k] [CharP k l] {M : Type} [AddCommGroup M] [Module k M] [Module.Finite k M]
    [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k Γ M) (hρ : ContAction ρ) (x : H2 ρ) :
    resH2 ρ π hπ x = 0 := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  haveI : IsGalois F Ω := {}
  haveI : CompactSpace (Dec (F := F) A) := isCompact_iff_compactSpace.1 (isClosed_Dec A).isCompact
  obtain ⟨φ, -, h2, h3⟩ := decZhat F Ω v A hA
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  haveI : ((Ine (F := F) A ⊓ K).subgroupOf (Dec (F := F) A)).Normal :=
    inferInstanceAs ((Ine (F := F) A).subgroupOf (Dec (F := F) A) ⊓ K.subgroupOf _).Normal
  obtain ⟨b, hb, -, hz⟩ := H2_unramified_inflation l (Dec (F := F) A) k M (ρ.comp π) (hρ.comp (hπ.prodMap continuous_id))
    ((Ine (F := F) A).subgroupOf (Dec (F := F) A)) ((Ine (F := F) A ⊓ K).subgroupOf (Dec (F := F) A)) φ
    (Subgroup.comap_mono inf_le_left)
    (((isClosed_Ine A).inter (K.isClosed_of_isOpen hK)).preimage continuous_subtype_val)
    (by
      rw [Subgroup.relIndex_subgroupOf (Ine_le_Dec _), Subgroup.inf_relIndex_left]
      exact fun h => hl (h.trans (Subgroup.relIndex_dvd_index_of_normal _ _)))
    (fun j hj => by rw [MonoidHom.comp_apply, h1 j hj, map_one]) h2 h3 (restrictCocycles2 ρ π hπ z)
    (fun s t j hj j' hj' => by simp only [restrictCocycles2_apply, map_mul, h1 j hj, h1 j' hj', mul_one])
  change Submodule.Quotient.mk (restrictCocycles2 ρ π hπ z) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact (separated_dvr_second_cohomology_mem _ _).2 ⟨b, hb.continuous, funext fun p => (hz p.1 p.2).symm⟩
end SlopeTestRemainingChoices
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
namespace UpperTheory.V.GC
theorem _root_.solution :
    Hypotheses₂ → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime], IsTotallyReal F → ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (K : Subgroup (G F Ω)) (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] (π : G F Ω →* Γ) (h : GLink l S K π) (k : Type) [Field k] [Finite k] [CharP k l] (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k Γ M), ContAction ρ →
    ∀ c : InfinitePlace F → G F Ω, (∀ w, IsCCAt w (c w)) → ∀ (A : S → ValuationSubring Ω), (∀ v, IsPlaceOver (A v) v.1) → Module.Finite k (H1 ρ) ∧ Module.Finite k (H2 ρ) ∧
    finrank k (Sha2 ρ (fun v => π.comp (Dec (F := F) (A v)).subtype) fun v => h.cont.comp continuous_subtype_val) + ∑ v, finrank k (H2 (ρ.comp (π.comp (Dec (F := F) (A v)).subtype))) + finrank k (H0 ρ) + finrank ℚ F * finrank k M ≤
      finrank k (H1 ρ) + ∑ w, finrank k (LinearMap.ker (ρ (π (c w)) - 1)) + finrank k (Loc.H0dual (cycF F Ω l k) (ρ.comp π)) := by
  intro P F Ω _ _ _ _ _ l _ hF S K Γ _ _ _ _ _ _ π h k _ _ _ M _ _ _ _ _ ρ hρ c hc A hA
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  haveI : IsGalois F Ω := {}
  haveI := h.normal
  obtain ⟨A', hA', rfl⟩ : ∃ A' : HeightOneSpectrum (𝓞 F) → ValuationSubring Ω, (∀ v, IsPlaceOver (A' v) v) ∧
      A = fun v : S => A' v.1 := by
    refine ⟨fun v => if hv : v ∈ S then A ⟨v, hv⟩ else (exists_isPlaceOver Ω v).choose, fun v => ?_, funext fun v => ?_⟩
    · by_cases hv : v ∈ S
      · simpa only [dif_pos hv] using hA ⟨v, hv⟩
      · simpa only [dif_neg hv] using (exists_isPlaceOver Ω v).choose_spec
    · simp only [dif_pos v.2]
  obtain ⟨S', p, hSS, hp, hps, rfl, hker⟩ := levelS F Ω l S K Γ π h
  haveI hcl := isClosed_NS Ω (S' : Set (HeightOneSpectrum (𝓞 F)))
  haveI : TotallyDisconnectedSpace (GS Ω (S' : Set (HeightOneSpectrum (𝓞 F)))) :=
    (AlgebraTools.totallyDisconnected_quot _ _ hcl).1
  have hS' : ContainsAbove S' l := fun v hv => hSS (h.above v hv)
  have hρ' : ContAction (ρ.comp p) := hρ.comp (hp.prodMap continuous_id)
  have hkill : ∀ q, q ∉ S → ∀ g ∈ Ine (F := F) (A' q) ⊓ K, p (toGS Ω _ g) = 1 := by
    intro q hq g hg
    have : g ∈ (p.comp (toGS Ω _)).ker := by
      rw [h.ker]
      refine Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ?_)
      simp only [Set.mem_iUnion]
      exact ⟨q, hq, A' q, hA' q, hg⟩
    exact this
  let n : HeightOneSpectrum (𝓞 F) → ℕ := fun v =>
    finrank k (H2 ((ρ.comp p).comp (locHom (S' : Set (HeightOneSpectrum (𝓞 F))) (A' v))))
  have hq : ∀ q : {v // v ∈ S' ∧ v ∉ S},
      Module.Finite k (eqHom (ρ.comp p) ((Dec (F := F) (A' q.1)).map (toGS Ω _)) ((Ine (F := F) (A' q.1) ⊓ K).map (toGS Ω _))) ∧
      finrank k (eqHom (ρ.comp p) ((Dec (F := F) (A' q.1)).map (toGS Ω _)) ((Ine (F := F) (A' q.1) ⊓ K).map (toGS Ω _))) ≤
        n q.1 := by
    intro q
    obtain ⟨a1, a2⟩ := tameEq P.lf P.lt P.le F Ω l q.1 (A' q.1) (hA' _) (fun hv => q.2.2 (h.above _ hv)) K h.isOpen h.idx
      k M ((ρ.comp p).comp (toGS Ω _)) (hρ'.comp ((continuous_toGS Ω _).prodMap continuous_id))
      (fun g hg => by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hkill _ q.2.2 g hg, map_one])
    obtain ⟨b1, b2⟩ := hg_eqHom (ρ.comp p) (toGS Ω _) (continuous_toGS Ω _) (Dec (F := F) (A' q.1))
      (Ine (F := F) (A' q.1) ⊓ K)
    exact ⟨b1, b2.trans a2.le⟩
  obtain ⟨g1, g2, g3⟩ := globEuler P.gf P.ge F Ω l h.odd hF S' hS' k M (ρ.comp p) hρ' c hc
  have tail := ptTail P.lf P.gf P.pt F Ω l h.odd S' hS' (fun v => A' v.1) (fun v => hA' v.1) k M (ρ.comp p) hρ'
  letI : Fintype {v // v ∈ S' ∧ v ∉ S} := Fintype.subtype (S' \ S) fun _ => Finset.mem_sdiff
  obtain ⟨i1, i2, i3⟩ := inflKer l _ Γ p hp hps k M ρ hρ {v // v ∈ S' ∧ v ∉ S}
    (fun q => (Dec (F := F) (A' q.1)).map (toGS Ω _)) (fun q => (Ine (F := F) (A' q.1) ⊓ K).map (toGS Ω _))
    (hker A' hA') (fun q => (hq q).1) g1
  obtain ⟨r1, r2⟩ := hg_rank (resH2 ρ p hp)
    (Sha2 ρ (fun v : S => (p.comp (toGS Ω _)).comp (Dec (F := F) (A' v.1)).subtype) fun v => h.cont.comp continuous_subtype_val)
    (Sha2 (ρ.comp p) (fun v : S' => locHom (S' : Set (HeightOneSpectrum (𝓞 F))) (A' v.1)) fun v => continuous_locHom _ (A' v.1))
    (by
      intro x hx
      simp only [Sha2, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
      intro v
      have e : resH2 (ρ.comp p) (locHom (S' : Set (HeightOneSpectrum (𝓞 F))) (A' v.1)) (continuous_locHom _ _) (resH2 ρ p hp x) =
          resH2 ρ ((p.comp (toGS Ω _)).comp (Dec (F := F) (A' v.1)).subtype) (h.cont.comp continuous_subtype_val) x := by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rfl
      refine e.trans ?_
      by_cases hv : v.1 ∈ S
      · exact hx ⟨v.1, hv⟩
      · exact hg_loc l (hA' v.1) K h.isOpen h.idx _ _ (fun g hg => hkill _ hv g.1 hg) ρ hρ x)
  refine ⟨i1, r1, ?_⟩
  have e0 : H0 (ρ.comp p) = H0 ρ := by
    ext m
    exact ⟨fun hm g => by obtain ⟨g, rfl⟩ := hps g; exact hm g, fun hm g => hm (p g)⟩
  rw [e0] at g3
  have s1 : ∑ v : S', n v.1 = ∑ v : S, n v.1 + ∑ q : {v // v ∈ S' ∧ v ∉ S}, n q.1 := by
    rw [Finset.sum_coe_sort S' n, Finset.sum_coe_sort S n, ← Finset.sum_sdiff hSS, add_comm,
      Finset.sum_subtype (S' \ S) (p := fun v => v ∈ S' ∧ v ∉ S) (fun _ => Finset.mem_sdiff) n]
  have s2 := Finset.sum_le_sum (s := Finset.univ) fun q _ => (hq q).2
  change _ + ∑ v : S', n v.1 = _ at tail
  beta_reduce
  change _ + ∑ v : S, n v.1 + _ + _ ≤ _ + ∑ w, finrank k (LinearMap.ker ((ρ.comp p) (toGS Ω _ (c w)) - 1)) +
    finrank k (Loc.H0dual (cycF F Ω l k) ((ρ.comp p).comp (toGS Ω _)))
  omega
end UpperTheory.V.GC
