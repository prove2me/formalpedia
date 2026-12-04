-- Prove2me | solution 1 for Formalism.IndefR.Cx.EigenprojectionMatrices.eig_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:19:11.458817+00:00
-- url     : https://prove2.me/submissions/6104f2ed-4e8f-4180-9ac7-724ec9942d34

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutE
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
import Theorems.hex_fb.hex_07.Thm_Formalism_DivisionValues_ConjugateWeightGram_isCMSub_cmMax
import Theorems.hex_f3.hex_d4.Thm_Formalism_DivisionValues_commuting_twist
import Theorems.hex_93.hex_39.Thm_Formalism_DivisionValues_descent_cm_field
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_29.hex_91.Thm_Formalism_L2_Col_eigSum_le_comap
import Theorems.hex_e6.hex_b9.Thm_Formalism_L2_DIV_CSD_I_apply
import Theorems.hex_4c.hex_15.Thm_Formalism_L2_DIV_CyclotomicLifting_I_opMat
import Theorems.hex_b9.hex_57.Thm_Formalism_L2_DIV_CyclotomicLifting_hform_adj
import Theorems.hex_c7.hex_a9.Thm_Formalism_L2_DIV_CyclotomicLifting_hform_eq_csum
import Theorems.hex_4b.hex_37.Thm_Formalism_L2_DIV_CyclotomicLifting_hv_spec
import Theorems.hex_ee.hex_90.Thm_Formalism_L2_DIV_CyclotomicLifting_opMat_comm
import Theorems.hex_28.hex_45.Thm_Formalism_L2_DIV_CyclotomicLifting_opMat_gaMat
import Theorems.hex_bf.hex_31.Thm_Formalism_L2_DIV_CyclotomicLifting_rat_of_mulVec
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_47.hex_37.Thm_Formalism_L2_DIV_gaMat_rat
import Theorems.hex_69.hex_45.Thm_Formalism_L2_DIV_good_at_spec
import Theorems.hex_32.hex_5a.Thm_Formalism_L2_DIV_group_action_matrix_adjoint
import Theorems.hex_d1.hex_75.Thm_Formalism_L2_DIV_image_idempotent_spec
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_1d.hex_51.Thm_Formalism_L2_DIV_subHasRat_of_span
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting
open Formalism.IndefR.Cx.EigenprojectionMatrices
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {v0 : InfinitePlace K} {s : ℕ}
namespace Formalism.IndefR.Cx.EigenprojectionMatrices
theorem _root_.solution (h : BlockHyp B ℓ v0 s) (hH : B.OkH) (C : (B.Pl × ℕ → K) → Prop) :
    SubHasRatBasis (B.inV0 ℓ (Col.eigSum B.op C)) := by
  classical
  have hg := good_at_spec K v0 h.conj G ℓ.X h.irr ℓ.P ℓ.ψ
  have hεrat : ∀ i j, B.vProj ℓ i j ∈ cmMax K := gaMat_rat B.S B.r h.ok.actRat _ hg.rat
  have hεadj : (B.vProj ℓ)ᴴ * B.S.H = B.S.H * B.vProj ℓ := by
    have := group_action_matrix_adjoint K B.S G B.r h.ok.act (goodAt ℓ.X ℓ.P ℓ.ψ)
    rwa [hg.selfAdj] at this
  let 𝒯 : Set (Matrix (Fin B.S.dim) (Fin B.S.dim) K) := B.heckeSet ∪ {B.vProj ℓ}
  let Z : Submodule K (Fin B.S.dim → K) := B.coord (Col.eigSum B.op C) ⊓ LinearMap.range (B.vProj ℓ).mulVecLin
  have hTrat : ∀ T ∈ 𝒯, ∀ i j, T i j ∈ cmMax K := by
    rintro T (⟨i, rfl⟩ | rfl)
    · exact hH.rat i
    · exact hεrat
  have hTcomm : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T * T' = T' * T := by
    rintro T (⟨i, rfl⟩ | rfl) T' (⟨j, rfl⟩ | rfl)
    · exact opMat_comm h.ok.comm i j
    · exact opMat_gaMat h.ok.opG i _
    · exact (opMat_gaMat h.ok.opG j _).symm
    · rfl
  have hTadj : IsAdjStable B.S.H 𝒯 := by
    rintro T (⟨i, rfl⟩ | rfl)
    · obtain ⟨i', hi'⟩ := hH.adj i
      refine ⟨B.opMat i', Or.inl ⟨i', rfl⟩, fun x y => ?_⟩
      rw [hform_eq_csum, hform_eq_csum, I_opMat, I_opMat, CSD.I_apply, CSD.I_apply]
      exact hi' _ _
    · exact ⟨B.vProj ℓ, Or.inr rfl, hform_adj hεadj⟩
  have hZ : IsCommStable 𝒯 Z := by
    intro M hM z hz
    obtain ⟨hz1, hz2⟩ := hz
    refine ⟨?_, ?_⟩
    · obtain ⟨f, hf, rfl⟩ := hz1
      let g : Module.End K B.S.Forms := Matrix.toLin B.S.basis B.S.basis M
      have hgc : ∀ i, Commute (B.op i) g := by
        intro i
        have e : B.op i = Matrix.toLin B.S.basis B.S.basis (B.opMat i) :=
          (Matrix.toLin_toMatrix B.S.basis B.S.basis (B.op i)).symm
        show B.op i * g = g * B.op i
        rw [e, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin_mul, ← Matrix.toLin_mul,
          hM (B.opMat i) (Or.inl ⟨i, rfl⟩)]
      have hgf : g f ∈ Col.eigSum B.op C := Col.eigSum_le_comap hgc _ hf
      refine ⟨g f, hgf, ?_⟩
      have h1 := LinearMap.toMatrix_mulVec_repr B.S.basis B.S.basis g f
      rw [LinearMap.toMatrix_toLin] at h1
      funext a
      have := congrFun h1 a
      simpa [Basis.equivFun_apply] using this.symm
    · obtain ⟨y, rfl⟩ := hz2
      refine ⟨M.mulVec y, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hM (B.vProj ℓ) (Or.inr rfl)]
  have htw := commuting_twist K (cmMax K) ConjugateWeightGram.isCMSub_cmMax v0 h.conj B.S.dim B.S.H h.ok.hrat h.ok.hpos
    𝒯 hTrat hTcomm hTadj Z hZ
  obtain ⟨d, z, -, hspan, hzrat⟩ := descent_cm_field K B.S.dim Z htw
  obtain ⟨hinj, hrange⟩ := image_idempotent_spec K B.S.dim (B.vProj ℓ)
  have hinj' : Function.Injective (B.vE ℓ).mulVec := hinj
  have hrange' : LinearMap.range (B.vE ℓ).mulVecLin = LinearMap.range (B.vProj ℓ).mulVecLin := hrange
  have hzr : ∀ a, ∃ x, (B.vE ℓ).mulVecLin x = z a := by
    intro a
    have hza : z a ∈ Z := by rw [← hspan]; exact Submodule.subset_span ⟨a, rfl⟩
    have := hza.2
    rw [← hrange'] at this
    exact this
  choose x hx using hzr
  refine subHasRat_of_span (B.inV0 ℓ (Col.eigSum B.op C)) (Set.range x) ?_ ?_
  · apply Submodule.map_injective_of_injective (f := (B.vE ℓ).mulVecLin) hinj'
    rw [Submodule.map_span, ← Set.range_comp]
    have e : (B.vE ℓ).mulVecLin ∘ x = z := funext hx
    rw [e, hspan]
    show Z = Submodule.map (B.vE ℓ).mulVecLin ((B.coord (Col.eigSum B.op C)).comap (B.vE ℓ).mulVecLin)
    rw [Submodule.map_comap_eq, hrange', inf_comm]
  · rintro _ ⟨a, rfl⟩ i
    refine rat_of_mulVec (B.vE ℓ) hinj' (hv_spec h).1 (x a) (fun i => ?_) i
    have := hx a
    rw [Matrix.mulVecLin_apply] at this
    rw [this]
    exact hzrat a i
end Formalism.IndefR.Cx.EigenprojectionMatrices
