-- Prove2me | solution 1 for UpperTheory.V.GC.coneCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:23:56.757917+00:00
-- url     : https://prove2.me/submissions/7e270442-016e-4584-bd1c-e60853a3b25c

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_c5.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_ConeCount
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_MemLoc_InvCris_mem_range
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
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
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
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
noncomputable section
namespace UpperTheory.V.GC.ConeCnt
section Lin
variable {k A W L O S : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup W] [Module k W]
  [AddCommGroup L] [Module k L] [AddCommGroup O] [Module k O] [AddCommGroup S] [Module k S]
private theorem count [Module.Finite k A] [Module.Finite k L] [Module.Finite k S]
    (f : A →ₗ[k] L) (π : W →ₗ[k] L) (hπ : Function.Surjective π) (g : W →ₗ[k] O) (h : O →ₗ[k] S)
    (h1 : LinearMap.ker g = (LinearMap.range f).comap π) (h2 : LinearMap.ker h = LinearMap.range g) :
    Module.Finite k O ∧ finrank k O + finrank k A =
      finrank k (LinearMap.range h) + finrank k L + finrank k (LinearMap.ker f) := by
  have e1 : LinearMap.ker ((LinearMap.range f).mkQ ∘ₗ π) = LinearMap.ker g := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, h1]
  have hs : Function.Surjective ((LinearMap.range f).mkQ ∘ₗ π) :=
    (Submodule.mkQ_surjective _).comp hπ
  let e : LinearMap.range g ≃ₗ[k] L ⧸ LinearMap.range f :=
    g.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ e1.symm).trans
      (LinearMap.quotKerEquivOfSurjective _ hs))
  haveI : Module.Finite k (LinearMap.range g) := Module.Finite.equiv e.symm
  have a5 : finrank k (LinearMap.ker h) = finrank k (LinearMap.range g) := by rw [h2]
  haveI : Module.Finite k (LinearMap.ker h) := by rw [h2]; infer_instance
  haveI : Module.Finite k O := by
    apply Module.rank_lt_aleph0_iff.mp
    rw [← LinearMap.rank_range_add_rank_ker h]
    exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 k _) (Module.rank_lt_aleph0 k _)
  refine ⟨inferInstance, ?_⟩
  have a1 := LinearMap.finrank_range_add_finrank_ker f
  have a2 := LinearMap.finrank_range_add_finrank_ker h
  have a3 := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
  have a4 := e.finrank_eq
  omega
end Lin
variable {k Γ M V : Type} [Field k] [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [Module k M]
  [TopologicalSpace M] [DiscreteTopology M] {Gv : V → Type} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  (loc : ∀ v, Gv v →* Γ) (hloc : ∀ v, Continuous (loc v)) (ρ : Representation k Γ M)
  {Q : V → Type} [∀ v, AddCommGroup (Q v)] [∀ v, Module k (Q v)] [∀ v, TopologicalSpace (Q v)]
  [∀ v, DiscreteTopology (Q v)] (σ : ∀ v, Representation k (Gv v) (Q v)) (q : ∀ v, M →ₗ[k] Q v)
  (hq : ∀ v s m, q v (ρ (loc v s) m) = σ v s (q v m))
  (r : ∀ v, Q v →ₗ[k] M) (hr : ∀ v y, q v (r v y) = y)
private theorem ker_g1_eq_range_f0 : LinearMap.ker (g1 loc ρ σ q hq r hr) =
    (LinearMap.range (f0 loc ρ σ q hq)).comap LinearMap.id := by
  rw [Submodule.comap_id]
  ext y
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hy
    have hy' : g1Z loc ρ σ q hq r hr y ∈ Submodule.comap (Z1C loc ρ fun v => LinearMap.ker (q v)).subtype
        (continuousCoboundaries1 ρ fun v => LinearMap.ker (q v)) :=
      (Submodule.Quotient.mk_eq_zero _).1 hy
    obtain ⟨X, h1, h2⟩ := hy'
    refine ⟨⟨X, fun g => ?_⟩, ?_⟩
    · have : ρ g X - X = 0 := (h1 g).symm
      exact sub_eq_zero.1 this
    · funext v
      apply Subtype.ext
      have := h2 v
      change r v (y v).1 - X ∈ LinearMap.ker (q v) at this
      rw [LinearMap.mem_ker, map_sub, hr] at this
      exact (sub_eq_zero.1 this).symm
  · rintro ⟨x, rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).2
    refine ⟨x.1, fun s => ?_, fun v => ?_⟩
    · exact (sub_eq_zero.2 (x.2 s)).symm
    · show r v (q v x.1) - x.1 ∈ LinearMap.ker (q v)
      rw [LinearMap.mem_ker, map_sub, hr, sub_self]
private theorem ker_h1_eq_range_g1 : LinearMap.ker (h1 loc ρ q) = LinearMap.range (g1 loc ρ σ q hq r hr) := by
  ext c
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hc
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hx : h1Z loc ρ q x ∈ Submodule.comap (Z1 ρ).subtype (B1 ρ) :=
      (Submodule.Quotient.mk_eq_zero _).1 hc
    obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 hx
    have hm' : ∀ s, x.1.1 s = ρ s m - m := hm
    have key : ∀ v (s : Gv v), σ v s (q v (x.1.2 v - m)) = q v (x.1.2 v - m) := by
      intro v s
      have h3 := x.2.2.2 v s
      rw [LinearMap.mem_ker] at h3
      rw [← hq, ← sub_eq_zero, ← map_sub]
      have e : ρ (loc v s) (x.1.2 v - m) - (x.1.2 v - m) =
          -(x.1.1 (loc v s) - (ρ (loc v s) (x.1.2 v) - x.1.2 v)) := by
        rw [hm', map_sub]; abel
      rw [e, map_neg, h3, neg_zero]
    refine ⟨fun v => ⟨q v (x.1.2 v - m), key v⟩, ?_⟩
    show Submodule.Quotient.mk (g1Z loc ρ σ q hq r hr _) = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    refine ⟨-m, fun s => ?_, fun v => ?_⟩
    · show (0 : M) - x.1.1 s = ρ s (-m) - -m
      rw [hm' s, map_neg]; abel
    · show r v (q v (x.1.2 v - m)) - x.1.2 v - -m ∈ LinearMap.ker (q v)
      rw [LinearMap.mem_ker, map_sub, map_sub, hr, map_neg, map_sub]; abel
  · rintro ⟨y, rfl⟩
    show Submodule.Quotient.mk (h1Z loc ρ q (g1Z loc ρ σ q hq r hr y)) = 0
    exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_coboundaries1 _ _).2 ⟨0, fun g => by
      show (0 : M) = ρ g 0 - 0
      simp⟩)
include hr in
private theorem range_h1_eq_ker_f1 : LinearMap.range (h1 loc ρ q) = LinearMap.ker (f1 loc hloc ρ σ q hq) := by
  ext c
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨c', rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
    funext v
    show (Submodule.Quotient.mk (compatiblePairCocycles1 ρ (σ v) (loc v) (hloc v) (q v) continuous_of_discreteTopology (hq v)
      (h1Z loc ρ q x)) : H1 (σ v)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).2
    refine (mem_coboundaries1 _ _).2 ⟨q v (x.1.2 v), fun s => ?_⟩
    have h3 := x.2.2.2 v s
    rw [LinearMap.mem_ker, map_sub, map_sub, hq] at h3
    show q v (x.1.1 (loc v s)) = σ v s (q v (x.1.2 v)) - q v (x.1.2 v)
    exact sub_eq_zero.1 h3
  · intro hc
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hv : ∀ v, ∃ m, ∀ s : Gv v, q v (z.1 (loc v s)) = σ v s m - m := by
      intro v
      have h0 : (Submodule.Quotient.mk (compatiblePairCocycles1 ρ (σ v) (loc v) (hloc v) (q v) continuous_of_discreteTopology (hq v)
          z) : H1 (σ v)) = 0 := congrFun hc v
      have h' : compatiblePairCocycles1 ρ (σ v) (loc v) (hloc v) (q v) continuous_of_discreteTopology (hq v) z ∈
          Submodule.comap (Z1 (σ v)).subtype (B1 (σ v)) := (Submodule.Quotient.mk_eq_zero _).1 h0
      exact (mem_coboundaries1 _ _).1 h'
    choose m hm using hv
    refine ⟨Submodule.Quotient.mk ⟨(z.1, fun v => r v (m v)), (IsLocallyConstant.iff_continuous _).2 z.2.1,
      z.2.2, fun v s => ?_⟩, rfl⟩
    show z.1 (loc v s) - (ρ (loc v s) (r v (m v)) - r v (m v)) ∈ LinearMap.ker (q v)
    rw [LinearMap.mem_ker, map_sub, map_sub, hq, hr, hm, sub_self]
private theorem pL_surj : Function.Surjective (pL σ) := by
  intro a
  choose a' ha using fun v => Submodule.Quotient.mk_surjective _ (a v)
  exact ⟨a', funext ha⟩
include hr in
private theorem range_h2_eq_inf_ker_pairing : LinearMap.range (h2 loc ρ q) =
    ⨅ v, LinearMap.ker (compatiblePairH2 ρ (σ v) (loc v) (hloc v) (q v) continuous_of_discreteTopology (hq v)) := by
  ext c
  rw [LinearMap.mem_range, Submodule.mem_iInf]
  constructor
  · rintro ⟨c', rfl⟩ v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
    rw [LinearMap.mem_ker]
    show (Submodule.Quotient.mk (compatiblePairCocycles2 ρ (σ v) (loc v) (hloc v) (q v) continuous_of_discreteTopology (hq v)
      (h2Z loc ρ q x)) : H2 (σ v)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).2
    refine (separated_dvr_second_cohomology_mem _ _).2 ⟨fun s => q v (x.1.2 v s), ((x.2.2.1 v).comp (q v)).continuous, ?_⟩
    rw [first_differential_eq]
    funext p
    have h4 := x.2.2.2.2 v p.1 p.2
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h4
    show _ = q v (x.1.1 (loc v p.1, loc v p.2))
    rw [h4]
    simp only [Alg.dOne, map_sub, map_add, MonoidHom.comp_apply, hq]
  · intro hc
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hv : ∀ v, ∃ cv : Gv v → Q v, Continuous cv ∧
        d1 (σ v) cv = fun p => q v (z.1 (loc v p.1, loc v p.2)) := by
      intro v
      have h0 : (Submodule.Quotient.mk (compatiblePairCocycles2 ρ (σ v) (loc v) (hloc v) (q v) continuous_of_discreteTopology (hq v)
          z) : H2 (σ v)) = 0 := LinearMap.mem_ker.1 (hc v)
      have h' : compatiblePairCocycles2 ρ (σ v) (loc v) (hloc v) (q v) continuous_of_discreteTopology (hq v) z ∈
          Submodule.comap (Z2 (σ v)).subtype (B2 (σ v)) := (Submodule.Quotient.mk_eq_zero _).1 h0
      exact (separated_dvr_second_cohomology_mem _ _).1 h'
    choose cv hcv hd using hv
    refine ⟨Submodule.Quotient.mk ⟨(z.1, fun v s => r v (cv v s)), (IsLocallyConstant.iff_continuous _).2 z.2.1,
      fun v => ((IsLocallyConstant.iff_continuous _).2 (hcv v)).comp (r v), fun s t u => ?_, fun v s t => ?_⟩, rfl⟩
    · have := z.2.2 s t u
      show ρ s (z.1 (t, u)) + z.1 (s, t * u) = z.1 (s * t, u) + z.1 (s, t)
      rw [← sub_eq_zero, ← this]; abel
    · show z.1 (loc v s, loc v t) - Alg.dOne (ρ.comp (loc v)) (fun s => r v (cv v s)) (s, t) ∈ LinearMap.ker (q v)
      have e := congrFun (hd v) (s, t)
      rw [first_differential_eq] at e
      rw [LinearMap.mem_ker, map_sub, ← e]
      simp only [Alg.dOne, map_sub, map_add, MonoidHom.comp_apply, hq, hr, sub_self]
include hloc in
private theorem ker_h2_eq_range_g2 : LinearMap.ker (h2 loc ρ q) = LinearMap.range (g2 loc ρ σ q hq r hr) := by
  ext c
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hc
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hx : h2Z loc ρ q x ∈ Submodule.comap (Z2 ρ).subtype (B2 ρ) :=
      (Submodule.Quotient.mk_eq_zero _).1 hc
    obtain ⟨β, hβ, hd⟩ := (separated_dvr_second_cohomology_mem _ _).1 hx
    rw [first_differential_eq] at hd
    have hd' : x.1.1 = Alg.dOne ρ β := hd.symm
    have hcoc : ∀ v (s t : Gv v), q v (x.1.2 v (s * t) - β (loc v (s * t))) =
        q v (x.1.2 v s - β (loc v s)) + σ v s (q v (x.1.2 v t - β (loc v t))) := by
      intro v s t
      have h4 := x.2.2.2.2 v s t
      rw [hd', LinearMap.mem_ker] at h4
      simp only [Alg.dOne, MonoidHom.comp_apply, map_mul, map_sub, map_add, hq] at h4 ⊢
      rw [← sub_eq_zero, ← h4]; abel
    refine ⟨fun v => ⟨fun s => q v (x.1.2 v s - β (loc v s)), ?_, hcoc v⟩, ?_⟩
    · exact (continuous_of_discreteTopology (f := q v)).comp
        ((x.2.2.1 v).continuous.sub (hβ.comp (hloc v)))
    · show Submodule.Quotient.mk (g2Z loc ρ σ q hq r hr _) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      refine ⟨-β, fun _ => 0, (IsLocallyConstant.iff_continuous _).2 hβ.neg, ?_, fun v s => ?_⟩
      · show (0 : Γ × Γ → M) - x.1.1 = Alg.dOne ρ (-β)
        rw [hd']
        funext p
        simp only [Alg.dOne, Pi.sub_apply, Pi.zero_apply, Pi.neg_apply, map_neg]
        abel
      · show r v (q v (x.1.2 v s - β (loc v s))) - x.1.2 v s - ((-β) (loc v s) - (ρ (loc v s) 0 - 0)) ∈
          LinearMap.ker (q v)
        rw [LinearMap.mem_ker]
        simp only [map_sub, hr, Pi.neg_apply, map_neg, map_zero, sub_zero]
        abel
  · rintro ⟨a, rfl⟩
    show Submodule.Quotient.mk (h2Z loc ρ q (g2Z loc ρ σ q hq r hr a)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).2
    exact (separated_dvr_second_cohomology_mem _ _).2 ⟨0, continuous_const, by rw [map_zero]; rfl⟩
private theorem ker_g2_eq_comap_range_f1 : LinearMap.ker (g2 loc ρ σ q hq r hr) =
    (LinearMap.range (f1 loc hloc ρ σ q hq)).comap (pL σ) := by
  ext a
  rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_range]
  constructor
  · intro ha
    have ha' : g2Z loc ρ σ q hq r hr a ∈ Submodule.comap (continuousCocycles2 loc ρ fun v => LinearMap.ker (q v)).subtype
        (continuousCoboundaries2 loc ρ fun v => LinearMap.ker (q v)) := (Submodule.Quotient.mk_eq_zero _).1 ha
    obtain ⟨β, Y, hβ, h0, hY⟩ := ha'
    have hz : β ∈ Z1 ρ := by
      refine ⟨hβ.continuous, fun s t => ?_⟩
      have e : (0 : M) = β s + ρ s (β t) - β (s * t) := congrFun h0 (s, t)
      rw [eq_sub_iff_add_eq, zero_add] at e
      exact e
    refine ⟨Submodule.Quotient.mk ⟨β, hz⟩, ?_⟩
    funext v
    show (Submodule.Quotient.mk (compatiblePairCocycles1 ρ (σ v) (loc v) (hloc v) (q v) continuous_of_discreteTopology (hq v)
      ⟨β, hz⟩) : H1 (σ v)) = Submodule.Quotient.mk (a v)
    rw [Submodule.Quotient.eq]
    refine (mem_coboundaries1 _ _).2 ⟨q v (Y v), fun s => ?_⟩
    have h3 : r v ((a v).1 s) - (β (loc v s) - (ρ (loc v s) (Y v) - Y v)) ∈ LinearMap.ker (q v) := hY v s
    rw [LinearMap.mem_ker, map_sub, map_sub, map_sub, hr, hq, sub_eq_zero] at h3
    show q v (β (loc v s)) - (a v).1 s = σ v s (q v (Y v)) - q v (Y v)
    rw [h3]; abel
  · rintro ⟨c, hc⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hv : ∀ v, ∃ m, ∀ s, q v (z.1 (loc v s)) - (a v).1 s = σ v s m - m := by
      intro v
      have h1' : (Submodule.Quotient.mk (compatiblePairCocycles1 ρ (σ v) (loc v) (hloc v) (q v) continuous_of_discreteTopology (hq v)
          z) : H1 (σ v)) = Submodule.Quotient.mk (a v) := congrFun hc v
      rw [Submodule.Quotient.eq] at h1'
      exact (mem_coboundaries1 _ _).1 h1'
    choose m hm using hv
    show Submodule.Quotient.mk (g2Z loc ρ σ q hq r hr a) = 0
    apply (Submodule.Quotient.mk_eq_zero _).2
    refine ⟨z.1, fun v => r v (m v), (IsLocallyConstant.iff_continuous _).2 z.2.1, ?_, fun v s => ?_⟩
    · funext p
      show (0 : M) = z.1 p.1 + ρ p.1 (z.1 p.2) - z.1 (p.1 * p.2)
      rw [z.2.2, sub_self]
    · show r v ((a v).1 s) - (z.1 (loc v s) - (ρ (loc v s) (r v (m v)) - r v (m v))) ∈ LinearMap.ker (q v)
      rw [LinearMap.mem_ker]
      simp only [map_sub, hq, hr]
      rw [← hm v s]; abel
end UpperTheory.V.GC.ConeCnt
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
open UpperTheory.V.GC.ConeCnt
namespace UpperTheory.V.GC
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] (V : Type) [Fintype V] (Gv : V → Type) [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)] [∀ v, IsTopologicalGroup (Gv v)] [∀ v, CompactSpace (Gv v)] [∀ v, T2Space (Gv v)] [∀ v, TotallyDisconnectedSpace (Gv v)] (loc : ∀ v, Gv v →* Γ) (hloc : ∀ v, Continuous (loc v)) (k : Type) [Field k] [Finite k] [CharP k l] (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k Γ M), ContAction ρ →
    ∀ (Q : V → Type) [∀ v, AddCommGroup (Q v)] [∀ v, Module k (Q v)] [∀ v, TopologicalSpace (Q v)] [∀ v, DiscreteTopology (Q v)] (σ : ∀ v, Representation k (Gv v) (Q v)) (q : ∀ v, M →ₗ[k] Q v)
    (hq : ∀ v s m, q v (ρ (loc v s) m) = σ v s (q v m)), (∀ v, Function.Surjective (q v)) → Module.Finite k (H1 ρ) → Module.Finite k (H2 ρ) → (∀ v, Module.Finite k (H1 (σ v))) →
    Module.Finite k (H1C loc ρ fun v => LinearMap.ker (q v)) ∧ Module.Finite k (coneH2 loc ρ fun v => LinearMap.ker (q v)) ∧
    finrank k (coneH2 loc ρ fun v => LinearMap.ker (q v)) + finrank k (coneH0 ρ fun v => LinearMap.ker (q v)) + finrank k (H1 ρ) + ∑ v, finrank k (H0 (σ v)) =
      finrank k (H1C loc ρ fun v => LinearMap.ker (q v)) + finrank k (H0 ρ) + ∑ v, finrank k (H1 (σ v)) +
      finrank k (⨅ v, LinearMap.ker (compatiblePairH2 ρ (σ v) (loc v) (hloc v) (q v) continuous_of_discreteTopology (hq v)) : Submodule k (H2 ρ)) := by
  intro l _ Γ _ _ _ _ _ _ V _ Gv _ _ _ _ _ _ loc hloc k _ _ _ M _ _ _ _ _ ρ _ Q _ _ _ _ σ q hq hqs hH1 hH2 hH1v
  obtain ⟨r, hr⟩ : ∃ r : ∀ v, Q v →ₗ[k] M, ∀ v y, q v (r v y) = y := by
    choose r hr using fun v => (q v).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (hqs v))
    exact ⟨r, fun v y => LinearMap.congr_fun (hr v) y⟩
  haveI : ∀ v, Module.Finite k (Q v) := fun v => Module.Finite.of_surjective (q v) (hqs v)
  obtain ⟨fin1, e1⟩ := count (f0 loc ρ σ q hq) LinearMap.id Function.surjective_id (g1 loc ρ σ q hq r hr)
    (h1 loc ρ q) (ker_g1_eq_range_f0 loc ρ σ q hq r hr) (ker_h1_eq_range_g1 loc ρ σ q hq r hr)
  obtain ⟨fin2, e2⟩ := count (f1 loc hloc ρ σ q hq) (pL σ) (pL_surj σ) (g2 loc ρ σ q hq r hr)
    (h2 loc ρ q) (ker_g2_eq_comap_range_f1 loc hloc ρ σ q hq r hr) (ker_h2_eq_range_g2 loc hloc ρ σ q hq r hr)
  refine ⟨fin1, fin2, ?_⟩
  rw [range_h1_eq_ker_f1 loc hloc ρ σ q hq r hr] at e1
  rw [range_h2_eq_inf_ker_pairing loc hloc ρ σ q hq r hr] at e2
  rw [(kerF0EquivInvariants loc ρ σ q hq).finrank_eq, Module.finrank_pi_fintype] at e1
  rw [Module.finrank_pi_fintype] at e2
  omega
end UpperTheory.V.GC
