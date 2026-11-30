-- Prove2me | solution 1 for Formalism.BasicNotions.FBC.length_span_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:35:00.750658+00:00
-- url     : https://prove2.me/submissions/66ab167e-77a2-4bd2-b614-6e186652f1f0

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_f9.hex_db.Thm_Formalism_BasicNotions_FBC_range_liftBaseChange
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing
namespace Formalism.BasicNotions.FBC
theorem _root_.solution {A : Type*} [CommRing A] (O : Type*) [CommRing O] [Algebra A O]
    {V W : Type*} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] [Module O W]
    [IsScalarTower A O W] (φ : V →ₗ[A] W) (N M : Submodule A V) (hNM : N ≤ M)
    (hinj : Function.Injective ((φ ∘ₗ M.subtype).liftBaseChange O)) :
    Module.length O (↥(Submodule.span O (φ '' (M : Set V))) ⧸
        (Submodule.span O (φ '' (N : Set V))).comap (Submodule.span O (φ '' (M : Set V))).subtype) =
      Module.length O (O ⊗[A] (↥M ⧸ N.comap M.subtype)) := by
  set PM := Submodule.span O (φ '' (M : Set V)) with hPM
  set PN := Submodule.span O (φ '' (N : Set V)) with hPN
  set Θ := (φ ∘ₗ M.subtype).liftBaseChange O with hΘ
  set N' := N.comap M.subtype with hN'
  have hr : LinearMap.range Θ = PM := by
    rw [hΘ, range_liftBaseChange, hPM]
    congr 1
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hle : PN ≤ PM := Submodule.span_mono (Set.image_mono hNM)
  let e : O ⊗[A] ↥M ≃ₗ[O] ↥PM := (LinearEquiv.ofInjective Θ hinj).trans (LinearEquiv.ofEq _ _ hr)
  have he : ∀ t, ((e t : ↥PM) : W) = Θ t := fun t => rfl
  let q : O ⊗[A] ↥M →ₗ[O] O ⊗[A] (↥M ⧸ N') := N'.mkQ.baseChange O
  have hq : Function.Surjective q := LinearMap.baseChange_surjective O (Submodule.mkQ_surjective _)
  have hker : LinearMap.ker q = LinearMap.range (N'.subtype.baseChange O) := by
    have hex : Function.Exact (N'.subtype.lTensor O) (N'.mkQ.lTensor O) :=
      lTensor_exact O (LinearMap.exact_subtype_mkQ N') (Submodule.mkQ_surjective _)
    ext t
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    exact hex t
  have hmap : (LinearMap.ker q).map (e : O ⊗[A] ↥M →ₗ[O] ↥PM) = PN.comap PM.subtype := by
    apply Submodule.map_injective_of_injective PM.injective_subtype
    rw [Submodule.map_comap_subtype, inf_eq_right.2 hle, ← Submodule.map_comp, hker, ← LinearMap.range_comp]
    have hc : (PM.subtype ∘ₗ (e : O ⊗[A] ↥M →ₗ[O] ↥PM)) ∘ₗ N'.subtype.baseChange O =
        (φ ∘ₗ M.subtype ∘ₗ N'.subtype).liftBaseChange O := by
      ext x
      simp [he, hΘ]
    rw [hc, range_liftBaseChange, hPN]
    congr 1
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨⟨x, hNM hx⟩, hx⟩, rfl⟩
  exact ((Submodule.Quotient.equiv _ _ e hmap).symm.trans (q.quotKerEquivOfSurjective hq)).length_eq
end Formalism.BasicNotions.FBC
