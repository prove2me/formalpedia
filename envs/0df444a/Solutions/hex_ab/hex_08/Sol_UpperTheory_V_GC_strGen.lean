-- Prove2me | solution 1 for UpperTheory.V.GC.strGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:26:46.414506+00:00
-- url     : https://prove2.me/submissions/921525e6-4131-43c3-a688-c3c382cdd746

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_24.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_StrGen
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_00.hex_40.Thm_UpperTheory_V_B5_InPow_add
import Theorems.hex_39.hex_4a.Thm_UpperTheory_V_B5_InPow_mem
import Theorems.hex_7d.hex_1c.Thm_UpperTheory_V_B5_InPow_zero
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_e6.hex_5f.Thm_UpperTheory_V_HV_VLe_mono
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
private theorem cocycle_coboundary_of_vanishing_finite_index {k Γ : Type} [Field k] [Group Γ] (κ : Γ →* kˣ) (c : Γ → k)
    (hc : ∀ s t, c (s * t) = c s + (κ s : k) * c t) (N : Subgroup Γ) [N.FiniteIndex]
    (hN : ∀ n ∈ N, c n = 0) (hm : (N.index : k) ≠ 0) :
    ∃ X : k, ∀ s, c s = (κ s : k) * X - X := by
  have hcn : ∀ a, ∀ n ∈ N, c (a * n) = c a := by
    intro a n hn
    rw [hc, hN n hn, mul_zero, add_zero]
  have hq : ∀ a b : Γ, (a : Γ ⧸ N) = b → c a = c b := by
    intro a b h
    rw [QuotientGroup.eq] at h
    have := hcn a _ h
    rw [mul_inv_cancel_left] at this
    exact this.symm
  haveI : Fintype (Γ ⧸ N) := Fintype.ofFinite _
  have hcard : (Fintype.card (Γ ⧸ N) : k) = N.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  refine ⟨-(N.index : k)⁻¹ * ∑ q : Γ ⧸ N, c q.out, fun s => ?_⟩
  have h1 : ∀ q : Γ ⧸ N, (κ s : k) * c q.out = c (s • q).out - c s := by
    intro q
    have : c (s * q.out) = c (s • q).out := by
      apply hq
      rw [QuotientGroup.out_eq']
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [← this, hc]
    ring
  have key : ∑ q : Γ ⧸ N, (κ s : k) * c q.out = ∑ q : Γ ⧸ N, c q.out - N.index * c s := by
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    congr 1
    exact Equiv.sum_comp (MulAction.toPerm s) (fun q : Γ ⧸ N => c q.out)
  set S := ∑ q : Γ ⧸ N, c q.out
  have hS : (κ s : k) * S = S - N.index * c s := by
    rw [Finset.mul_sum]
    exact key
  have e : (κ s : k) * (-(N.index : k)⁻¹ * S) - -(N.index : k)⁻¹ * S
      = -(N.index : k)⁻¹ * ((κ s : k) * S - S) := by ring
  rw [e, hS]
  field_simp
  ring
private theorem rank_kummer_dual_le_clRk {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l]
    (K₁ : Subgroup (G F Ω)) (hK : IsOpen (K₁ : Set (G F Ω))) :
    Module.rank k (Kum.XDual 1 K₁ k k) ≤ clRk l K₁ := by
  classical
  let b := Basis.ofVectorSpace (ZMod l) (Kum.XDual 1 K₁ (ZMod l) (ZMod l))
  let cst := ZMod.castHom (dvd_refl l) k
  let e : _ → (K₁ → k) := fun i u => cst ((b i : K₁ → ZMod l) u)
  have hT : ∀ x : Kum.XDual 1 K₁ (ZMod l) (ZMod l),
      (fun u => cst ((x : K₁ → ZMod l) u)) ∈ Submodule.span k (Set.range e) := by
    intro x
    have hx : x ∈ Submodule.span (ZMod l) (Set.range b) := by
      rw [b.span_eq]
      trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero =>
      convert Submodule.zero_mem (Submodule.span k (Set.range e)) using 1
      funext u
      simp
    | add x y _ _ hx hy =>
      convert Submodule.add_mem _ hx hy using 1
      funext u
      simp
    | smul a x _ hx =>
      convert Submodule.smul_mem _ (cst a) hx using 1
      funext u
      simp
  have hsp : Kum.XDual 1 K₁ k k ≤ Submodule.span k (Set.range e) := by
    intro φ hφ
    obtain ⟨hlc, hadd, hine, hdec⟩ := hφ
    haveI : CompactSpace K₁ :=
      isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen K₁ hK).isCompact
    have hfin : (Set.range φ).Finite := hlc.range_finite
    letI : Module (ZMod l) k := Module.compHom k cst
    haveI : Module.Finite (ZMod l) (Submodule.span (ZMod l) (Set.range φ)) :=
      Module.Finite.span_of_finite _ hfin
    let β := Module.finBasis (ZMod l) (Submodule.span (ZMod l) (Set.range φ))
    have hmem : ∀ u, φ u ∈ Submodule.span (ZMod l) (Set.range φ) :=
      fun u => Submodule.subset_span ⟨u, rfl⟩
    let ψ : Fin _ → (K₁ → ZMod l) := fun j u => β.coord j ⟨φ u, hmem u⟩
    have hψ : ∀ j, ψ j ∈ Kum.XDual 1 K₁ (ZMod l) (ZMod l) := by
      intro j
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h0 : IsLocallyConstant
            (fun u => (⟨φ u, hmem u⟩ : Submodule.span (ZMod l) (Set.range φ))) :=
          (IsLocallyConstant.iff_eventually_eq _).mpr
            fun x => (hlc.eventually_eq x).mono fun y hy => Subtype.ext hy
        exact h0.comp (β.coord j)
      · intro a c
        show β.coord j ⟨φ (a * c), _⟩ = β.coord j ⟨φ a, _⟩ + β.coord j ⟨φ c, _⟩
        rw [← map_add]
        congr 1
        exact Subtype.ext (hadd a c)
      · intro A u hu
        show β.coord j ⟨φ u, _⟩ = 0
        rw [← map_zero (β.coord j)]
        congr 1
        exact Subtype.ext (hine A u hu)
      · intro A hA u hu
        show β.coord j ⟨φ u, _⟩ = 0
        rw [← map_zero (β.coord j)]
        congr 1
        exact Subtype.ext (hdec A hA u hu)
    have hrep : φ = ∑ j, (β j : k) • (fun u => cst (ψ j u)) := by
      funext u
      rw [Finset.sum_apply]
      have h2 : ((∑ j, β.repr ⟨φ u, hmem u⟩ j • β j : Submodule.span (ZMod l) (Set.range φ)) : k)
          = φ u := congrArg Subtype.val (β.sum_repr ⟨φ u, hmem u⟩)
      rw [← h2, Submodule.coe_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Submodule.coe_smul]
      show cst _ * _ = _
      rw [mul_comm]
      rfl
    rw [hrep]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact hT ⟨ψ j, hψ j⟩
  calc Module.rank k (Kum.XDual 1 K₁ k k)
      ≤ Module.rank k (Submodule.span k (Set.range e)) := Submodule.rank_mono hsp
    _ ≤ Cardinal.mk (Set.range e) := rank_span_le _
    _ ≤ Cardinal.mk _ := Cardinal.mk_range_le
    _ = clRk l K₁ := b.mk_eq_rank''
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
namespace UpperTheory.V.GC
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] (U K₁ : Subgroup (G F Ω)) [K₁.Normal], K₁ ≤ U → IsOpen (K₁ : Set (G F Ω)) → ¬ l ∣ K₁.relIndex U → ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] (π : U →* Γ), Continuous π → Function.Surjective π →
    ∀ (V : Type) [Fintype V] (Gv : V → Type) [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)] (loc : ∀ v, Gv v →* Γ) (κ : Γ →* kˣ), (∀ u : U, u.1 ∈ K₁ → κ (π u) = 1) →
    (∀ A : ValuationSubring Ω, ∀ u : U, u.1 ∈ Ine (F := F) A → u.1 ∈ K₁ → π u = 1 ∨ ∃ v s g, π u = g * loc v s * g⁻¹) →
    Module.rank k (H1C loc (chRep κ) fun _ => ⊥) ≤ Cardinal.lift.{0} (clRk l K₁) + (Nat.card {v // ∀ s, κ (loc v s) = 1} : Cardinal) := by
  classical
  intro F Ω _ _ _ _ _ l _ k _ _ U K₁ _ hKU hK₁ hl Γ _ _ π hπc hπs V _ Gv _ _ loc κ hκ hIne
  have hρ : ∀ (s : Γ) (w : k), chRep κ s w = (κ s : k) * w := fun _ _ => rfl
  let Zs := Z1C loc (chRep κ) (fun _ : V => (⊥ : Submodule k k))
  let Bs := Submodule.comap Zs.subtype (continuousCoboundaries1 (chRep κ) (fun _ : V => (⊥ : Submodule k k)))
  have hc1 : ∀ z : Zs, ∀ s t, z.1.1 (s * t) = z.1.1 s + (κ s : k) * z.1.1 t := by
    intro z s t
    obtain ⟨_, h2, _⟩ := z.2
    rw [h2 s t, hρ]
  have hcl : ∀ z : Zs, ∀ v s, z.1.1 (loc v s) = (κ (loc v s) : k) * z.1.2 v - z.1.2 v := by
    intro z v s
    obtain ⟨_, _, h3⟩ := z.2
    have := h3 v s
    rw [Submodule.mem_bot, sub_eq_zero, hρ] at this
    exact this
  let Φ : Zs →ₗ[k] (K₁ → k) :=
    { toFun := fun z u => z.1.1 (π ⟨u.1, hKU u.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦB : Bs ≤ LinearMap.ker Φ := by
    intro z hz
    obtain ⟨X, hX1, _⟩ := hz
    rw [LinearMap.mem_ker]
    funext u
    show z.1.1 (π ⟨u.1, hKU u.2⟩) = 0
    refine (hX1 _).trans ?_
    rw [hρ, hκ ⟨u.1, hKU u.2⟩ u.2, Units.val_one, one_mul, sub_self]
  let Φb := Bs.liftQ Φ hΦB
  have hrange : LinearMap.range Φb ≤ Kum.XDual 1 K₁ k k := by
    rw [Submodule.range_liftQ]
    rintro _ ⟨z, rfl⟩
    obtain ⟨hlcz, _, _⟩ := z.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hcont : Continuous fun u : K₁ => π ⟨u.1, hKU u.2⟩ :=
        hπc.comp (Continuous.subtype_mk continuous_subtype_val _)
      exact hlcz.comp_continuous hcont
    · intro a b
      show z.1.1 (π ⟨(a * b).1, hKU (a * b).2⟩)
        = z.1.1 (π ⟨a.1, hKU a.2⟩) + z.1.1 (π ⟨b.1, hKU b.2⟩)
      have e : π ⟨(a * b).1, hKU (a * b).2⟩ = π ⟨a.1, hKU a.2⟩ * π ⟨b.1, hKU b.2⟩ := by
        rw [← map_mul]
        rfl
      rw [e, hc1, hκ _ a.2, Units.val_one, one_mul]
    · intro A u hu
      show z.1.1 (π ⟨u.1, hKU u.2⟩) = 0
      have c1 : z.1.1 1 = 0 := by simpa using hc1 z 1 1
      have hk := hκ ⟨u.1, hKU u.2⟩ u.2
      rcases hIne A ⟨u.1, hKU u.2⟩ hu u.2 with h | ⟨v, s, g, h⟩
      · rw [h, c1]
      · rw [h] at hk ⊢
        simp only [map_mul, map_inv, mul_inv_cancel_comm] at hk
        have ch : z.1.1 (loc v s) = 0 := by
          rw [hcl z v s, hk, Units.val_one, one_mul, sub_self]
        have e3 := hc1 z g g⁻¹
        rw [mul_inv_cancel, c1] at e3
        rw [hc1, hc1, ch, map_mul, hk, mul_one, mul_zero, add_zero]
        exact e3.symm
    · intro A hA
      exfalso
      simp at hA
  let e0 : ({v // ∀ s, κ (loc v s) = 1} → k) → V → k :=
    fun y v => if h : ∀ s, κ (loc v s) = 1 then y ⟨v, h⟩ else 0
  have e0add : ∀ y y', e0 (y + y') = e0 y + e0 y' := by
    intro y y'
    funext v
    by_cases h : ∀ s, κ (loc v s) = 1 <;> simp [e0, h]
  have e0smul : ∀ (r : k) y, e0 (r • y) = r • e0 y := by
    intro r y
    funext v
    by_cases h : ∀ s, κ (loc v s) = 1 <;> simp [e0, h]
  have e0mem : ∀ y, (((0 : Γ → k), e0 y) : (Γ → k) × (V → k)) ∈ Zs := by
    intro y
    refine ⟨IsLocallyConstant.const (0 : k), ?_, ?_⟩
    · intro s t
      show (0 : k) = 0 + chRep κ s 0
      simp
    · intro v s
      rw [Submodule.mem_bot]
      show (0 : k) - (chRep κ (loc v s) (e0 y v) - e0 y v) = 0
      rw [hρ]
      by_cases h : ∀ s, κ (loc v s) = 1
      · rw [h s, Units.val_one, one_mul, sub_self, sub_zero]
      · rw [show e0 y v = 0 from dif_neg h, mul_zero, sub_zero, sub_zero]
  let ι : ({v // ∀ s, κ (loc v s) = 1} → k) →ₗ[k] Zs :=
    { toFun := fun y => ⟨((0 : Γ → k), e0 y), e0mem y⟩
      map_add' := fun y y' => Subtype.ext (Prod.ext (by simp) (e0add y y'))
      map_smul' := fun r y => Subtype.ext (Prod.ext (by simp) (e0smul r y)) }
  let ψ := Bs.mkQ ∘ₗ ι
  have hker : LinearMap.ker Φb ≤ LinearMap.range ψ := by
    intro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective Bs q
    rw [LinearMap.mem_ker, Submodule.liftQ_apply] at hq
    have hc0 : ∀ u : K₁, z.1.1 (π ⟨u.1, hKU u.2⟩) = 0 := fun u => congrFun hq u
    set N := (K₁.subgroupOf U).map π with hNdef
    have hdvd : N.index ∣ K₁.relIndex U := Subgroup.index_map_dvd _ hπs
    have hNl : ¬ l ∣ N.index := fun h => hl (h.trans hdvd)
    have hN0 : N.index ≠ 0 := fun h => hNl (h ▸ dvd_zero l)
    haveI : N.FiniteIndex := ⟨hN0⟩
    have hNk : (N.index : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k l]
      exact hNl
    have hNc : ∀ n ∈ N, z.1.1 n = 0 := by
      rintro _ ⟨u, hu, rfl⟩
      exact hc0 ⟨u.1, Subgroup.mem_subgroupOf.mp hu⟩
    obtain ⟨X, hX⟩ := cocycle_coboundary_of_vanishing_finite_index κ z.1.1 (hc1 z) N hNc hNk
    refine ⟨fun v => z.1.2 v.1 - X, ?_⟩
    show Bs.mkQ (ι _) = Bs.mkQ z
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨-X, ?_, ?_⟩
    · intro s
      show (0 : k) - z.1.1 s = chRep κ s (-X) - -X
      rw [hρ, hX s]
      ring
    · intro v
      rw [Submodule.mem_bot]
      show e0 (fun v => z.1.2 v.1 - X) v - z.1.2 v - -X = 0
      by_cases h : ∀ s, κ (loc v s) = 1
      · rw [show e0 (fun v => z.1.2 v.1 - X) v = z.1.2 v - X from dif_pos h]
        ring
      · rw [show e0 (fun v => z.1.2 v.1 - X) v = 0 from dif_neg h]
        push_neg at h
        obtain ⟨s, hs⟩ := h
        have e := hcl z v s
        rw [hX] at e
        have hs' : (κ (loc v s) : k) ≠ 1 := by rwa [Ne, Units.val_eq_one]
        have hm : ((κ (loc v s) : k) - 1) * (z.1.2 v - X) = 0 := by linear_combination -e
        rcases mul_eq_zero.mp hm with h1 | h1
        · exact absurd (sub_eq_zero.mp h1) hs'
        · linear_combination -h1
  have h1 : Module.rank k (LinearMap.range Φb) ≤ Cardinal.lift.{0} (clRk l K₁) := by
    rw [Cardinal.lift_id]
    exact (Submodule.rank_mono hrange).trans (rank_kummer_dual_le_clRk l k K₁ hK₁)
  have h2 : Module.rank k (LinearMap.ker Φb)
      ≤ (Nat.card {v // ∀ s, κ (loc v s) = 1} : Cardinal) := by
    refine (Submodule.rank_mono hker).trans ((rank_range_le ψ).trans_eq ?_)
    rw [rank_fun', Nat.card_eq_fintype_card]
  calc Module.rank k (H1C loc (chRep κ) fun _ => ⊥)
      = Module.rank k (LinearMap.range Φb) + Module.rank k (LinearMap.ker Φb) :=
        (LinearMap.rank_range_add_rank_ker Φb).symm
    _ ≤ _ := add_le_add h1 h2
end UpperTheory.V.GC
