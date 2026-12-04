-- Prove2me | solution 1 for UpperTheory.V.GC.tameEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:07:26.21438+00:00
-- url     : https://prove2.me/submissions/09f9a9cc-1fe8-4518-bd38-3b7797999820

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_eb.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_IsClosedOfClosedFiniteIndex
import Definitions.hex_33.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_DecZhat
import Definitions.hex_7d.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_LocEuler
import Definitions.hex_53.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcUrIndex
import Definitions.hex_46.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcUrAbs
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_TameEq
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
import Theorems.hex_39.hex_6d.Thm_ReciprocityTheory_Gal_coboundaries2_le_cocycles2
import Theorems.hex_f2.hex_95.Thm_ReciprocityTheory_Gal_isClosed_Dec
import Theorems.hex_19.hex_86.Thm_ReciprocityTheory_Gal_isClosed_Ine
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
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_9c.hex_39.Thm_UpperTheory_V_GC_H2_unramified_inflation
import Theorems.hex_27.hex_bb.Thm_UpperTheory_V_GC_decZhat
import Theorems.hex_78.hex_80.Thm_UpperTheory_V_GC_locEuler
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_4c.hex_d1.Thm_UpperTheory_V_X_urAbs
import Theorems.hex_36.hex_ae.Thm_UpperTheory_V_X_urIndex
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
private theorem tameEq_cochain {k Γ M : Type} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [AddCommGroup M] [Module k M] [Finite M] [TopologicalSpace M]
    [DiscreteTopology M] (ρ : Representation k Γ M) (hρ : ContAction ρ) (J : Subgroup Γ) [hJn : J.Normal]
    (hJ : ∀ j ∈ J, ρ j = 1) (f : J → M) (hf : IsLocallyConstant f) (hadd : ∀ a b, f (a * b) = f a + f b) :
    ∃ c : Γ → M, IsLocallyConstant c ∧ ∀ g (j : J), c (g * j) = c g + ρ g (f j) := by
  classical
  have f1 : f 1 = 0 := by
    have e := hadd 1 1
    rw [mul_one] at e
    exact left_eq_add.1 e
  obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.1 (hf {0})
  have hKo : IsOpen (⋂ m : M, (fun g : Γ => ρ g m) ⁻¹' {m}) :=
    isOpen_iInter_of_finite fun m =>
      (isOpen_discrete _).preimage (hρ.comp (continuous_id.prodMk continuous_const))
  have hW1 : (1 : Γ) ∈ W := by
    have : (1 : J) ∈ Subtype.val ⁻¹' W := by rw [hW]; exact f1
    exact this
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hWo.inter hKo)
    ⟨hW1, by simp⟩
  have hUρ : ∀ u ∈ U, ρ u = 1 := fun u hu => LinearMap.ext fun m => Set.mem_iInter.1 (hU hu).2 m
  have hUf : ∀ j : J, j.1 ∈ U → f j = 0 := fun j hj => by
    have : j ∈ Subtype.val ⁻¹' W := (hU hj).1
    rw [hW] at this
    exact this
  have hUn : U.toSubgroup.Normal := inferInstance
  let f' : Γ → M := fun g => if h : ∃ j : J, j.1⁻¹ * g ∈ U then f h.choose else 0
  have hf' : ∀ (g : Γ) (j : J), j.1⁻¹ * g ∈ U → f' g = f j := fun g j hj => by
    have h : ∃ j : J, j.1⁻¹ * g ∈ U := ⟨j, hj⟩
    have e : f' g = f h.choose := dif_pos h
    have h2 : (j⁻¹ * h.choose).1 ∈ U := by
      have := mul_mem hj (inv_mem h.choose_spec)
      simpa [mul_assoc] using this
    have e2 := hadd j (j⁻¹ * h.choose)
    rw [mul_inv_cancel_left, hUf _ h2, add_zero] at e2
    rw [e, e2]
  let N : Subgroup Γ := J ⊔ U.toSubgroup
  let r : Γ → Γ := fun g => (g : Γ ⧸ N).out
  have hr : ∀ g, ∃ j : J, j.1⁻¹ * ((r g)⁻¹ * g) ∈ U := fun g => by
    have h1 : (r g)⁻¹ * g ∈ ((J ⊔ U.toSubgroup : Subgroup Γ) : Set Γ) :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : Γ ⧸ N))
    rw [Subgroup.normal_mul] at h1
    obtain ⟨j, hj, u, hu, e⟩ := h1
    refine ⟨⟨j, hj⟩, ?_⟩
    rw [← e]
    show j⁻¹ * (j * u) ∈ U
    rw [inv_mul_cancel_left]
    exact hu
  have hrN : ∀ g, ∀ n ∈ N, r (g * n) = r g := fun g n hn => by
    simp only [r, QuotientGroup.mk_mul_of_mem g hn]
  refine ⟨fun g => ρ (r g) (f' ((r g)⁻¹ * g)), ?_, fun g j => ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro g
    refine ⟨(fun x => g⁻¹ * x) ⁻¹' U, U.isOpen.preimage (by fun_prop), by simp, fun x hx => ?_⟩
    have hx' : g⁻¹ * x ∈ U := hx
    have e : r x = r g := by
      have := hrN g _ (Subgroup.mem_sup_right (S := J) (T := U.toSubgroup) hx')
      rwa [mul_inv_cancel_left] at this
    obtain ⟨j, hj⟩ := hr g
    rw [e, hf' _ j hj, hf' _ j (by simpa [mul_assoc] using mul_mem hj hx')]
  · obtain ⟨i, hi⟩ := hr g
    have e : ρ g = ρ (r g) := by
      have h1 : g = r g * (i.1 * (i.1⁻¹ * ((r g)⁻¹ * g))) := by group
      conv_lhs => rw [h1]
      rw [map_mul, map_mul, hJ _ i.2, hUρ _ hi, mul_one, mul_one]
    have h2 : (i * j).1⁻¹ * ((r g)⁻¹ * (g * j)) ∈ U := by
      have h3 : j.1⁻¹ * (i.1⁻¹ * ((r g)⁻¹ * g)) * j.1⁻¹⁻¹ ∈ U := hUn.conj_mem _ hi j.1⁻¹
      simpa [mul_assoc] using h3
    show ρ (r (g * j)) (f' ((r (g * j))⁻¹ * (g * j))) = ρ (r g) (f' ((r g)⁻¹ * g)) + _
    rw [hrN g j (Subgroup.mem_sup_left j.2), hf' _ _ h2, hf' _ _ hi, hadd, map_add, e]
private theorem tameEq_ext {k Γ M : Type} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [AddCommGroup M] [Module k M] [Finite M] [TopologicalSpace M]
    [DiscreteTopology M] (ρ : Representation k Γ M) (hρ : ContAction ρ) (J : Subgroup Γ) [hJn : J.Normal]
    (hJ : ∀ j ∈ J, ρ j = 1)
    (h2 : ∀ z : Z2 ρ, (∀ s t, ∀ j ∈ J, ∀ j' ∈ J, z.1 (s * j, t * j') = z.1 (s, t)) → ∃ b : Γ → M, IsLocallyConstant b ∧
      (∀ s, ∀ j ∈ J, b (s * j) = b s) ∧ ∀ s t, z.1 (s, t) = ρ s (b t) - b (s * t) + b s)
    (f : J → M) (hf : IsLocallyConstant f) (hadd : ∀ a b, f (a * b) = f a + f b)
    (heq : ∀ (d : Γ) (j j' : J), j'.1 = d * j.1 * d⁻¹ → f j' = ρ d (f j)) :
    ∃ x : Z1 ρ, ∀ j : J, x.1 j = f j := by
  obtain ⟨c, hc, hcj⟩ := tameEq_cochain ρ hρ J hJ f hf hadd
  obtain ⟨b, hb, hbj, hbz⟩ := h2 ⟨d1 ρ c, coboundaries2_le_cocycles2 ρ hρ ⟨c, hc.continuous, rfl⟩⟩ (fun s t j hj j' hj' => by
    show ρ (s * j) (c (t * j')) - c (s * j * (t * j')) + c (s * j) = ρ s (c t) - c (s * t) + c s
    have hm : t⁻¹ * j * t ∈ J := by simpa using hJn.conj_mem j hj t⁻¹
    have e : s * j * (t * j') = s * t * ((⟨t⁻¹ * j * t, hm⟩ * ⟨j', hj'⟩ : J) : Γ) := by
      simp [mul_assoc]
    have e2 := heq t ⟨t⁻¹ * j * t, hm⟩ ⟨j, hj⟩ (by simp [mul_assoc])
    rw [e, hcj, hcj s ⟨j, hj⟩, hcj t ⟨j', hj'⟩, hadd, e2]
    simp only [map_mul, map_add, hJ j hj, mul_one, Module.End.mul_apply]
    abel)
  have hz : c - b ∈ Z1 ρ := ⟨hc.continuous.sub hb.continuous, fun s t => by
    have e : ρ s (c t) - c (s * t) + c s = _ := hbz s t
    simp only [Pi.sub_apply, map_sub]
    calc c (s * t) - b (s * t)
        = c s - b s + (ρ s (c t) - ρ s (b t)) -
          ((ρ s (c t) - c (s * t) + c s) - (ρ s (b t) - b (s * t) + b s)) := by abel
      _ = _ := by rw [e, sub_self, sub_zero]⟩
  refine ⟨⟨c - b, hz⟩, fun j => ?_⟩
  have e1 := hz.2 1 1
  have e2 := hcj 1 j
  have e3 := hbj 1 j j.2
  simp only [Pi.sub_apply, one_mul, map_one, Module.End.one_apply] at e1 e2 e3
  show c j - b j = f j
  rw [e2, e3, add_sub_right_comm, left_eq_add.1 e1, zero_add]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
open Formalism.GaloisCohomology
namespace UpperTheory.V.GC
theorem _root_.solution :
    LocalFiniteness → LocalTateDuality → LocalEulerChar → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (v : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω), IsPlaceOver A v → ((l : ℕ) : 𝓞 F) ∉ v.asIdeal → ∀ (K : Subgroup (G F Ω)) [K.Normal], IsOpen (K : Set (G F Ω)) → ¬ l ∣ K.index →
    ∀ (k : Type) [Field k] [Finite k] [CharP k l] (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k (G F Ω) M), ContAction ρ → (∀ g ∈ Ine (F := F) A ⊓ K, ρ g = 1) →
    Module.Finite k (eqHom ρ (Dec (F := F) A) (Ine (F := F) A ⊓ K)) ∧ finrank k (eqHom ρ (Dec (F := F) A) (Ine (F := F) A ⊓ K)) = finrank k (H2 (ρ.comp (Dec (F := F) A).subtype)) := by
  intro lf lt le F Ω _ _ _ _ _ l _ v A hA hl K _ hKo hKi k _ _ _ M _ _ _ _ _ ρ hρ hJ
  haveI : IsGalois F Ω := {}
  haveI : Finite M := Module.finite_of_finite k
  haveI : CompactSpace (Dec (F := F) A) := isCompact_iff_compactSpace.1 (isClosed_Dec A).isCompact
  let σ : Representation k (Dec (F := F) A) M := ρ.comp (Dec (F := F) A).subtype
  have hσ : ContAction σ := hρ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let I := (Ine (F := F) A).subgroupOf (Dec (F := F) A)
  let J := (Ine (F := F) A ⊓ K).subgroupOf (Dec (F := F) A)
  haveI hIn : I.Normal := inferInstance
  haveI hJn : J.Normal := ⟨fun n hn g => ⟨hIn.conj_mem n hn.1 g, ‹K.Normal›.conj_mem n.1 hn.2 g.1⟩⟩
  have hJI : J ≤ I := Subgroup.comap_mono inf_le_left
  have hidx : ¬ l ∣ J.relIndex I := by
    rw [Subgroup.relIndex_subgroupOf (Ine_le_Dec _), Subgroup.inf_relIndex_left]
    exact fun h => hKi (h.trans (Subgroup.relIndex_dvd_index_of_normal K _))
  have hJc : IsClosed (J : Set (Dec (F := F) A)) :=
    ((isClosed_Ine A).inter (K.isClosed_of_isOpen hKo)).preimage continuous_subtype_val
  have hJσ : ∀ j ∈ J, σ j = 1 := fun j hj => hJ j.1 hj
  obtain ⟨φ, -, h1, h2⟩ := decZhat F Ω v A hA
  obtain ⟨a1, -, -, a2, -⟩ := locEuler lf lt le F Ω l v A hA k M σ hσ
  have a3 := a2 hl
  have hur : finrank k (H1ur σ J) = finrank k (H0 σ) := by
    rw [X.urIndex l σ hσ I J hJI hidx, X.urAbs σ hσ I φ h1 h2]
  let e : (Ine (F := F) A ⊓ K : Subgroup (G F Ω)) → Dec (F := F) A := fun j => ⟨j.1, Ine_le_Dec A j.2.1⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  let p : Z1 σ →ₗ[k] eqHom ρ (Dec (F := F) A) (Ine (F := F) A ⊓ K) :=
    { toFun := fun z => ⟨fun j => z.1 (e j), (IsLocallyConstant.iff_continuous _).2 (z.2.1.comp he), fun a b => by
          have := z.2.2 (e a) (e b)
          rw [hJσ (e a) a.2] at this
          exact this, fun d hd j j' h => by
          have h3 := z.2.2 (e j') ⟨d, hd⟩
          have h4 := z.2.2 ⟨d, hd⟩ (e j)
          have h5 : e j' * ⟨d, hd⟩ = ⟨d, hd⟩ * e j := Subtype.ext (by simp [e, h])
          rw [hJσ (e j') j'.2, h5, h4, add_comm] at h3
          exact (add_right_cancel h3).symm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hp : ∀ z, p z = 0 ↔ ∀ j ∈ J, z.1 j = 0 := fun z =>
    ⟨fun h j hj => congrFun (congrArg Subtype.val h) ⟨j.1, hj⟩, fun h => Subtype.ext (funext fun j => h (e j) j.2)⟩
  let q : H1 σ →ₗ[k] eqHom ρ (Dec (F := F) A) (Ine (F := F) A ⊓ K) :=
    Submodule.liftQ _ p fun z hz => (hp z).2 fun j hj => by
      obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 hz
      have : z.1 j = σ j m - m := hm j
      rw [this, hJσ j hj]
      simp
  have hk : LinearMap.ker q = H1ur σ J := by
    ext x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (hp z).trans (Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm)
    refine Iff.trans ?_ (mem_coboundaries1 _ _).symm
    constructor
    · exact fun h => ⟨0, fun j => (h j.1 j.2).trans (by simp)⟩
    · rintro ⟨m, hm⟩ j hj
      have : z.1 j = σ j m - m := hm ⟨j, hj⟩
      rw [this, hJσ j hj]
      simp
  have hq : Function.Surjective q := by
    intro f
    let e' : J → (Ine (F := F) A ⊓ K : Subgroup (G F Ω)) := fun j => ⟨j.1.1, j.2⟩
    have he' : Continuous e' := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    obtain ⟨x, hx⟩ := tameEq_ext σ hσ J hJσ (H2_unramified_inflation l _ k M σ hσ I J φ hJI hJc hidx hJσ h1 h2)
      (fun j => f.1 (e' j)) (f.2.1.comp_continuous he') (fun a b => f.2.2.1 (e' a) (e' b))
      (fun d j j' h => f.2.2.2 d.1 d.2 (e' j) (e' j') (congrArg Subtype.val h))
    exact ⟨Submodule.Quotient.mk x, Subtype.ext (funext fun j => hx ⟨e j, j.2⟩)⟩
  refine ⟨Module.Finite.of_surjective q hq, ?_⟩
  have a4 := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hq, finrank_top, hk, hur, a3] at a4
  show _ = finrank k (H2 σ)
  omega
end UpperTheory.V.GC
