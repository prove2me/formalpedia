-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.eqvFn_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:56:20.394015+00:00
-- url     : https://prove2.me/submissions/aec6f6cb-4f96-4bc1-b7fa-ac175bdf5c96

import Definitions.hex_d2.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_AdmittedWeylDimension
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_8c.hex_77.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CountHypothesesIffText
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset Formalism.MainNotions.S
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {G : Type} [Group G] (Γ K : Subgroup G) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (a : Γ →* Module.End ℂ V) (ψ : K →* ℂˣ) {ι : Type} [Fintype ι] (y : ι → G)
    (hy : Function.Bijective (fun c => (Quotient.mk'' (y c) : DoubleCoset.Quotient (Γ : Set G) (K : Set G))))
    (hs : ∀ c (γ : Γ) (κ : K), (γ : G) * y c = y c * κ → γ = 1) :
    Module.finrank ℂ (eqvFn Γ K V a ψ) = Nat.card ι * Module.finrank ℂ V := by
  classical
  have dec : ∀ x : G, ∃ (c : ι) (γ : Γ) (κ : K), x = γ * y c * κ := by
    intro x
    obtain ⟨c, hc⟩ := hy.2 (Quotient.mk'' x)
    obtain ⟨h, hh, k, hk, e⟩ := (DoubleCoset.eq Γ K (y c) x).1 hc
    exact ⟨c, ⟨h, hh⟩, ⟨k, hk⟩, e⟩
  have uniq : ∀ (c c' : ι) (γ γ' : Γ) (κ κ' : K), (γ : G) * y c * κ = γ' * y c' * κ' →
      c = c' ∧ γ = γ' ∧ κ = κ' := by
    intro c c' γ γ' κ κ' e
    have hc : c = c' := by
      apply hy.1
      refine (DoubleCoset.eq Γ K (y c) (y c')).2 ⟨((γ'⁻¹ * γ : Γ) : G), (γ'⁻¹ * γ).2, ((κ * κ'⁻¹ : K) : G), (κ * κ'⁻¹).2, ?_⟩
      have : y c' = (γ' : G)⁻¹ * ((γ' : G) * y c' * κ') * (κ' : G)⁻¹ := by group
      rw [this, ← e]
      push_cast
      group
    subst hc
    have h1 : ((γ'⁻¹ * γ : Γ) : G) * y c = y c * ((κ' * κ⁻¹ : K) : G) := by
      have : (γ : G) * y c = (γ' : G) * y c * κ' * (κ : G)⁻¹ := by rw [← e]; group
      push_cast
      rw [mul_assoc, this]
      group
    have h2 := hs c _ _ h1
    have h3 : γ = γ' := by
      have := congrArg (fun z => γ' * z) h2
      simpa using this
    subst h3
    refine ⟨rfl, rfl, ?_⟩
    have := mul_left_cancel e
    exact Subtype.ext this
  choose cc gam kap hdec using dec
  let ev : eqvFn Γ K V a ψ →ₗ[ℂ] (ι → V) :=
    { toFun := fun φ c => (φ : G → V) (y c)
      map_add' := fun φ φ' => rfl
      map_smul' := fun t φ => rfl }
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ h0
    apply Subtype.ext
    funext x
    have h1 := φ.2 (gam x) (y (cc x)) (kap x)
    rw [← hdec x] at h1
    have h2 : (φ : G → V) (y (cc x)) = 0 := congrFun h0 (cc x)
    rw [h1, h2]
    simp
  have hsurj : Function.Surjective ev := by
    intro f
    let F : G → V := fun x => ((ψ (kap x))⁻¹ : ℂˣ) • a (gam x) (f (cc x))
    have hF : F ∈ eqvFn Γ K V a ψ := by
      intro γ x κ
      have e : ((gam (γ * x * κ) : Γ) : G) * y (cc (γ * x * κ)) * (kap (γ * x * κ) : K) =
          ((γ * gam x : Γ) : G) * y (cc x) * ((kap x * κ : K) : G) := by
        rw [← hdec (γ * x * κ)]
        conv_lhs => rw [hdec x]
        push_cast
        group
      obtain ⟨e1, e2, e3⟩ := uniq _ _ _ _ _ _ e
      show ((ψ (kap (γ * x * κ)))⁻¹ : ℂˣ) • a (gam (γ * x * κ)) (f (cc (γ * x * κ))) =
        ((ψ κ)⁻¹ : ℂˣ) • a γ (((ψ (kap x))⁻¹ : ℂˣ) • a (gam x) (f (cc x)))
      rw [e1, e2, e3, map_mul, map_mul, mul_inv, Module.End.mul_apply]
      rw [Units.smul_def, Units.smul_def, Units.smul_def, map_smul, smul_smul]
      push_cast
      rw [mul_comm]
    refine ⟨⟨F, hF⟩, ?_⟩
    funext c
    have e : ((gam (y c) : Γ) : G) * y (cc (y c)) * (kap (y c) : K) = ((1 : Γ) : G) * y c * ((1 : K) : G) := by
      rw [← hdec (y c)]; simp
    obtain ⟨e1, e2, e3⟩ := uniq _ _ _ _ _ _ e
    show ((ψ (kap (y c)))⁻¹ : ℂˣ) • a (gam (y c)) (f (cc (y c))) = f c
    rw [e1, e2, e3]
    simp
  have E := LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩
  rw [E.finrank_eq, Module.finrank_pi_fintype]
  simp [Nat.card_eq_fintype_card]
end Formalism.MainNotions.StandardLattice
