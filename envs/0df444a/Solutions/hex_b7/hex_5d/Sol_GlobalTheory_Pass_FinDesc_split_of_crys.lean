-- Prove2me | solution 1 for GlobalTheory.Pass.FinDesc.split_of_crys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:43:41.335382+00:00
-- url     : https://prove2.me/submissions/20d0fa59-443b-4878-a575-7396de97d8ff

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Theorems.hex_ba.hex_f5.Thm_GlobalTheory_Pass_FinDesc_actVB_tmul
import Theorems.hex_17.hex_7a.Thm_GlobalTheory_Pass_FinDesc_mem_Dcris
import Theorems.hex_12.hex_3f.Thm_GlobalTheory_Pass_FinDesc_tB_act
import Theorems.hex_5b.hex_c1.Thm_GlobalTheory_Pass_FinDesc_fst_inl
import Theorems.hex_7c.hex_9e.Thm_GlobalTheory_Pass_FinDesc_snd_inl
import Theorems.hex_5d.hex_1f.Thm_GlobalTheory_Pass_FinDesc_decomp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.FinDesc
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module TensorProduct GlobalTheory.Pass
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
namespace GlobalTheory.Pass.FinDesc
theorem _root_.solution [FiniteDimensional LL V] (ρ : Representation LL G V) (f : G → V)
    (hf : ∀ g h, f (g * h) = f g + ρ g (f h)) (h0 : IsCrys PD ρ) (h1 : IsCrys PD (extRep ρ f hf))
    (h2 : IsCrys PD (Representation.trivial LL G LL)) :
    ∃ y : V ⊗[Qp] B, ∀ g, f g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g y - y := by
  haveI := PD.finK₀
  have hn : 0 < finrank Qp K₀ := Module.finrank_pos
  unfold IsCrys at h0 h1 h2
  rw [Module.finrank_prod, Module.finrank_self] at h1
  rw [Module.finrank_self] at h2
  haveI : Module.Finite LL ↥(Dcris PD (extRep ρ f hf)) := Module.finite_of_finrank_pos (by rw [h1]; positivity)
  haveI : Module.Finite LL ↥(Dcris PD (Representation.trivial LL G LL)) :=
    Module.finite_of_finrank_pos (by rw [h2]; positivity)
  have ei : ∀ g x, LinearMap.inl LL V LL (ρ g x) = extRep ρ f hf g (LinearMap.inl LL V LL x) := by
    intro g x; simp [extRep_apply]
  have es : ∀ g x, LinearMap.snd LL V LL (extRep ρ f hf g x) =
      Representation.trivial LL G LL g (LinearMap.snd LL V LL x) := by
    intro g x; simp [extRep_apply]
  let s : ↥(Dcris PD (extRep ρ f hf)) →ₗ[LL] ↥(Dcris PD (Representation.trivial LL G LL)) :=
    (tB B (LinearMap.snd LL V LL)).restrict fun z hz => by
      rw [mem_Dcris] at hz ⊢
      intro g
      rw [← tB_act PD _ _ _ es, hz]
  let p : ↥(LinearMap.ker s) →ₗ[LL] ↥(Dcris PD ρ) :=
    ((tB B (LinearMap.fst LL V LL)).comp ((Submodule.subtype _).comp (Submodule.subtype _))).codRestrict _ fun z => by
      rw [mem_Dcris]
      intro g
      have hz : tB B (LinearMap.snd LL V LL) z.1.1 = 0 := congrArg Subtype.val z.2
      have hd := decomp (B := B) (Qp := Qp) z.1.1
      rw [hz, map_zero, add_zero] at hd
      have h3 := (mem_Dcris PD _ _).1 z.1.2 g
      rw [← hd, ← tB_act PD _ _ _ ei] at h3
      have h4 := congrArg (tB B (LinearMap.fst LL V LL)) h3
      rw [fst_inl, fst_inl] at h4
      exact h4
  have hpb : Function.Bijective p := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z h
      have hz : tB B (LinearMap.snd LL V LL) z.1.1 = 0 := congrArg Subtype.val z.2
      have hz' : tB B (LinearMap.fst LL V LL) z.1.1 = 0 := congrArg Subtype.val h
      have hd := decomp (B := B) (Qp := Qp) z.1.1
      rw [hz, hz', map_zero, map_zero, add_zero] at hd
      exact Subtype.ext (Subtype.ext hd.symm)
    · intro y
      refine ⟨⟨⟨tB B (LinearMap.inl LL V LL) y.1, ?_⟩, ?_⟩, ?_⟩
      · rw [mem_Dcris]
        intro g
        rw [← tB_act PD _ _ _ ei, (mem_Dcris PD _ _).1 y.2 g]
      · exact Subtype.ext (snd_inl y.1)
      · exact Subtype.ext (fst_inl y.1)
  have hk : finrank LL ↥(LinearMap.ker s) = finrank LL ↥(Dcris PD ρ) := (LinearEquiv.ofBijective p hpb).finrank_eq
  have hr := s.finrank_range_add_finrank_ker
  have hr' : LinearMap.range s = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hk, h0, h1, mul_add] at hr
    omega
  have hone : ((1 : LL) ⊗ₜ[Qp] (1 : B)) ∈ Dcris PD (Representation.trivial LL G LL) := by
    rw [mem_Dcris]; intro g; simp [actVB_tmul]
  obtain ⟨z, hz⟩ := LinearMap.range_eq_top.1 hr' ⟨_, hone⟩
  have hz1 : tB B (LinearMap.snd LL V LL) z.1 = (1 : LL) ⊗ₜ[Qp] (1 : B) := congrArg Subtype.val hz
  have hd := decomp (B := B) (Qp := Qp) z.1
  rw [hz1] at hd
  refine ⟨-tB B (LinearMap.fst LL V LL) z.1, fun g => ?_⟩
  have h3 := (mem_Dcris PD _ _).1 z.2 g
  rw [← hd, map_add, ← tB_act PD _ _ _ ei] at h3
  have h4 := congrArg (tB B (LinearMap.fst LL V LL)) h3
  rw [map_add, map_add, fst_inl, fst_inl] at h4
  have h5 : tB B (LinearMap.fst LL V LL) (actVB PD (extRep ρ f hf) g
      (tB B (LinearMap.inr LL V LL) ((1 : LL) ⊗ₜ[Qp] (1 : B)))) = f g ⊗ₜ[Qp] (1 : B) := by
    simp [actVB_tmul, extRep_apply]
  have h6 : tB B (LinearMap.fst LL V LL) (tB B (LinearMap.inr LL V LL) ((1 : LL) ⊗ₜ[Qp] (1 : B))) = 0 := by
    simp
  rw [h5, h6, add_zero] at h4
  rw [map_neg, sub_neg_eq_add, eq_neg_add_iff_add_eq]
  exact h4
end GlobalTheory.Pass.FinDesc
