-- Prove2me | solution 2 for GlobalTheory.DatumMove.exists_unitary_of_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:19:09.312246+00:00
-- url     : https://prove2.me/submissions/d25db8db-1f2e-45ea-8738-021a02909c9b

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_fe.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsEqSumIndicatorOfRightInvariant
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjectiveOfFg
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_db.hex_77.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_UnimodularStandardLattice
import Definitions.hex_ca.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixDetNotMem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_46.hex_8f.Thm_GlobalTheory_RepTrivial_inc_apply
import Theorems.hex_43.hex_b0.Thm_GlobalTheory_RepTrivial_inc_injective
import Theorems.hex_5c.hex_2a.Thm_GlobalTheory_RepTrivial_inc_surjective
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_RepTrivial_red_apply
import Theorems.hex_8a.hex_40.Thm_GlobalTheory_RepTrivial_red_surjective
import Theorems.hex_c5.hex_67.Thm_GlobalTheory_RepTrivial_repExists
import Theorems.hex_3c.hex_89.Thm_GlobalTheory_SemilocalBasis_red_apply
import Theorems.hex_70.hex_8e.Thm_GlobalTheory_SemilocalBasis_red_surjective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6d.hex_bd.Thm_GlobalTheory_Survey_UnimodularStandardLattice_mem_stdLat
import Theorems.hex_a0.hex_ef.Thm_GlobalTheory_Survey_UnimodularStandardLattice_unimod_std
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_44.hex_d7.Thm_GlobalTheory_ZCount_mem_stdLat
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
namespace GlobalTheory.DatumMove
section Algebra
variable {O Q n : Type*} [CommRing O] [AddCommGroup Q] [Module O Q] [Fintype n] [DecidableEq n]
private theorem forall_sub_mem_iff_mapMatrix_eq {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (S : Ideal R)
    (X Y : Matrix n n R) :
    (∀ i j, (X - Y) i j ∈ S) ↔ (Ideal.Quotient.mk S).mapMatrix X = (Ideal.Quotient.mk S).mapMatrix Y := by
  constructor
  · intro h
    refine Matrix.ext fun i j => ?_
    have h1 := h i j
    rw [Matrix.sub_apply] at h1
    exact Ideal.Quotient.eq.2 h1
  · intro h i j
    have h1 := congrArg (fun A : Matrix n n (R ⧸ S) => A i j) h
    rw [Matrix.sub_apply]
    exact Ideal.Quotient.eq.1 h1
private theorem mulVec_mem_of_forall_entry_mem {R n : Type*} [CommRing R] [Fintype n] (S : Ideal R) (X : Matrix n n R)
    (x : n → R) (h : ∀ i j, X i j ∈ S) (j : n) : (X *ᵥ x) j ∈ S := by
  show ∑ k, X j k * x k ∈ S
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (h j k)
private theorem mulVec_mem_of_forall_vec_mem {R n : Type*} [CommRing R] [Fintype n] (S : Ideal R) (X : Matrix n n R)
    (x : n → R) (h : ∀ k, x k ∈ S) (j : n) : (X *ᵥ x) j ∈ S := by
  show ∑ k, X j k * x k ∈ S
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (h k)
end Algebra
section Arith
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.RepTrivial GlobalTheory.LevelPairing
variable {H : Host E} {Dw : Datum H} {l : Level H}
end Arith
end GlobalTheory.DatumMove
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
open GlobalTheory GlobalTheory.DatumMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.RepTrivial GlobalTheory.LevelPairing
namespace GlobalTheory.DatumMove
theorem _root_.solution (H : Host E) {M bad : ℕ} (hM : 0 < M) (hbad : 0 < bad)
    (B : Matrix (Fin n) (Fin n) (𝓞 E))
    (hB : ∀ i j, (B * (B.map H.bar)ᵀ - 1) i j ∈ Ideal.span {(M : 𝓞 E)}) :
    ∃ γ : Matrix (Fin n) (Fin n) E, IsUnitaryM γ ∧ (actLat γ ⟨stdLat E n⟩).TrivAt bad ∧
      (actLat γ ⟨stdLat E n⟩).TrivAt M ∧ ∀ j, CongAt M (fun i => γ i j) fun i => (B i j : E) := by
  classical
  set S := Ideal.span {(M : 𝓞 E)} with hS
  have hB2 : ∀ i j, ((B.map H.bar)ᵀ * B - 1) i j ∈ S := by
    have h1 := (forall_sub_mem_iff_mapMatrix_eq S _ _).1 hB
    rw [map_mul, map_one] at h1
    refine (forall_sub_mem_iff_mapMatrix_eq S _ _).2 ?_
    rw [map_mul, map_one]
    first
      | exact Matrix.mul_eq_one_comm.1 h1
      | exact mul_eq_one_comm.1 h1
      | exact Matrix.mul_eq_one_comm.mp h1
  let e := LinearEquiv.ofBijective (GlobalTheory.RepTrivial.inc E n)
    ⟨GlobalTheory.RepTrivial.inc_injective, GlobalTheory.RepTrivial.inc_surjective⟩
  let ι : (stdLat E n) →ₗ[𝓞 E] StdMod E n M := GlobalTheory.RepTrivial.red E n M ∘ₗ B.mulVecLin ∘ₗ e.symm.toLinearMap
  have hι : ∀ a : Fin n → 𝓞 E, ι (e a) = GlobalTheory.RepTrivial.red E n M (B *ᵥ a) := by
    intro a
    simp [ι]
  have hred0 : ∀ x : Fin n → 𝓞 E, GlobalTheory.RepTrivial.red E n M x = 0 ↔ ∀ j, x j ∈ S := by
    intro x
    constructor
    · intro h j
      have := congrFun h j
      rw [GlobalTheory.RepTrivial.red_apply] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    · intro h
      funext j
      rw [GlobalTheory.RepTrivial.red_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (h j)
  have hecoe : ∀ (a : Fin n → 𝓞 E) (j : Fin n), ((e a : stdLat E n) : Fin n → E) j = (a j : E) := by
    intro a j
    exact GlobalTheory.RepTrivial.inc_apply a j
  have hbarS : ∀ s ∈ S, H.bar s ∈ S := by
    intro s hs
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    rw [map_mul, map_natCast]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hiso : IsIsomMod ⟨stdLat E n⟩ M ι := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      obtain ⟨x, rfl⟩ := GlobalTheory.RepTrivial.red_surjective (E := E) (n := n) M y
      refine ⟨e ((B.map H.bar)ᵀ *ᵥ x), ?_⟩
      rw [hι, ← sub_eq_zero, ← map_sub, hred0]
      intro j
      rw [Matrix.mulVec_mulVec]
      have : (B * (B.map H.bar)ᵀ) *ᵥ x - x = (B * (B.map H.bar)ᵀ - 1) *ᵥ x := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [this]
      exact mulVec_mem_of_forall_entry_mem S _ x hB j
    · intro v
      obtain ⟨a, rfl⟩ := e.surjective v
      rw [hι, hred0]
      constructor
      · intro h
        have ha : ∀ j, a j ∈ S := by
          intro j
          have h1 := mulVec_mem_of_forall_vec_mem S (B.map H.bar)ᵀ (B *ᵥ a) h j
          have h2 := mulVec_mem_of_forall_entry_mem S _ a hB2 j
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h2
          have := S.sub_mem h1 h2
          simpa using this
        choose t ht using fun j => Ideal.mem_span_singleton'.1 (ha j)
        refine ⟨fun j => (t j : E), ?_, ?_⟩
        · exact (GlobalTheory.Survey.UnimodularStandardLattice.mem_stdLat _).2 fun j => ⟨t j, rfl⟩
        · funext j
          rw [hecoe, ← ht j]
          simp [mul_comm]
      · rintro ⟨u, hu, hv⟩ j
        choose b hb using (GlobalTheory.Survey.UnimodularStandardLattice.mem_stdLat u).1 hu
        apply mulVec_mem_of_forall_vec_mem S B a _ j
        intro k
        have h1 := congrFun hv k
        rw [hecoe] at h1
        have h3 : ((a k : 𝓞 E) : E) = (((M : 𝓞 E) * b k : 𝓞 E) : E) := by
          have hbk := hb k
          have h1' := h1
          push_cast at hbk h1' ⊢
          rw [h1', Pi.smul_apply, ← hbk, smul_eq_mul]
          all_goals first | rfl | simp
        have h2 : a k = (M : 𝓞 E) * b k := by
          first
            | exact NumberField.RingOfIntegers.coe_injective h3
            | exact NumberField.RingOfIntegers.ext h3
            | exact_mod_cast h3
        rw [h2]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · intro v w x y hx hy
      obtain ⟨a, rfl⟩ := e.surjective v
      obtain ⟨a', rfl⟩ := e.surjective w
      have hxa : ∀ j, x j - (B *ᵥ a) j ∈ S := by
        intro j
        have := hx j
        rw [hι, GlobalTheory.RepTrivial.red_apply] at this
        exact Ideal.Quotient.eq.1 this.symm
      have hya : ∀ j, y j - (B *ᵥ a') j ∈ S := by
        intro j
        have := hy j
        rw [hι, GlobalTheory.RepTrivial.red_apply] at this
        exact Ideal.Quotient.eq.1 this.symm
      have hbarv : ∀ j, H.bar ((B *ᵥ a') j) = ((B.map H.bar) *ᵥ (fun l => H.bar (a' l))) j := by
        intro j
        simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
      have hT : ∀ i j, ((Bᵀ * B.map H.bar) - 1) i j ∈ S := by
        intro i j
        have e1 : ((Bᵀ * B.map H.bar) - 1) i j = ((B.map H.bar)ᵀ * B - 1) j i := by
          simp [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]
        rw [e1]
        exact hB2 j i
      have hdot : (B *ᵥ a) ⬝ᵥ ((B.map H.bar) *ᵥ (fun l => H.bar (a' l))) -
          a ⬝ᵥ (fun l => H.bar (a' l)) ∈ S := by
        rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← dotProduct_sub,
          ← Matrix.one_mulVec (fun l => H.bar (a' l)), Matrix.mulVec_mulVec, mul_one, ← Matrix.sub_mulVec]
        exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (mulVec_mem_of_forall_entry_mem S _ _ hT j)
      have key : ∑ j, a j * H.bar (a' j) - ∑ j, x j * H.bar (y j) ∈ S := by
        have e3 : ∑ j, x j * H.bar (y j) - (B *ᵥ a) ⬝ᵥ ((B.map H.bar) *ᵥ (fun l => H.bar (a' l))) ∈ S := by
          show ∑ j, x j * H.bar (y j) - ∑ j, (B *ᵥ a) j * ((B.map H.bar) *ᵥ (fun l => H.bar (a' l))) j ∈ S
          rw [← Finset.sum_sub_distrib]
          refine Ideal.sum_mem _ fun j _ => ?_
          rw [← hbarv]
          have : x j * H.bar (y j) - (B *ᵥ a) j * H.bar ((B *ᵥ a') j) =
              (x j - (B *ᵥ a) j) * H.bar (y j) + (B *ᵥ a) j * H.bar (y j - (B *ᵥ a') j) := by
            rw [map_sub]
            ring
          rw [this]
          exact S.add_mem (Ideal.mul_mem_right _ _ (hxa j)) (Ideal.mul_mem_left _ _ (hbarS _ (hya j)))
        have := S.add_mem hdot e3
        have e4 : ∑ j, a j * H.bar (a' j) - ∑ j, x j * H.bar (y j) =
            -(((B *ᵥ a) ⬝ᵥ ((B.map H.bar) *ᵥ (fun l => H.bar (a' l))) - a ⬝ᵥ (fun l => H.bar (a' l))) +
              (∑ j, x j * H.bar (y j) - (B *ᵥ a) ⬝ᵥ ((B.map H.bar) *ᵥ (fun l => H.bar (a' l))))) := by
          simp only [dotProduct]
          ring
        rw [e4]
        exact S.neg_mem this
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 key
      refine ⟨t, ?_⟩
      simp only [hecoe]
      have := congrArg (fun z : 𝓞 E => (z : E)) ht
      simp only [map_sub, map_sum, map_mul, H.bar_eq] at this
      push_cast [H.bar_eq] at this
      linear_combination -this
  obtain ⟨γ, hγ, h1, h2, h3⟩ := GlobalTheory.RepTrivial.repExists E n H.unram M bad hM hbad ⟨stdLat E n⟩ ι
    GlobalTheory.Survey.UnimodularStandardLattice.unimod_std hiso
  refine ⟨γ, hγ, h1, h2, fun j => ?_⟩
  have h4 := h3 (e (Pi.single j 1)) (fun i => B i j) (fun i => by
    rw [hι, GlobalTheory.RepTrivial.red_apply, Matrix.mulVec_single_one]
    rfl)
  have h5 : (γ *ᵥ ((e (Pi.single j 1) : stdLat E n) : Fin n → E)) = fun i => γ i j := by
    funext i
    have : ((e (Pi.single j 1) : stdLat E n) : Fin n → E) = Pi.single j 1 := by
      funext k
      rw [hecoe]
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [this, Matrix.mulVec_single_one]
    rfl
  rw [h5] at h4
  exact h4
end GlobalTheory.DatumMove
