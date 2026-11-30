-- Prove2me | solution 1 for GlobalTheory.Published.exists_smul_mem_delSq_of_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:38.344454+00:00
-- url     : https://prove2.me/submissions/c5f781a5-11a2-4298-8e4d-180e659e32ae

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_d2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyWordMemDualWeyl
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Theorems.hex_c1.hex_bc.Thm_GlobalTheory_Published_span_map_delSq
import Theorems.hex_04.hex_c1.Thm_GlobalTheory_Published_delSq_eq_nablaSq_of_simple
import Theorems.hex_4b.hex_9b.Thm_Formalism_BasicNotions_factNatW
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_70.hex_e8.Thm_Formalism_GradedWeylDivisibility_dualWeylSat
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeylDuality_dualWeyl_int_fg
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
open MvPolynomial Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution (h : InducedSimpleLowestAlcove) (p : ℕ) (hp : p.Prime) (N : ℕ)
    (lam : DomWeight N)
    (hl : ∀ i j : Fin N, i < j → lam.w i - lam.w j + ((j : ℕ) - (i : ℕ) : ℤ) ≤ (p : ℤ)) :
    ∃ c : ℤ, ¬ (p : ℤ) ∣ c ∧ ∀ f ∈ nablaSq ℤ N lam, c • f ∈ delSq ℤ N lam := by
  have := Fact.mk hp
  have hk := delSq_eq_nablaSq_of_simple h p hp (ZMod p) N lam hl
  have hsurj : Function.Surjective (Int.castRingHom (ZMod p)) := ZMod.intCast_surjective
  have himg : ∀ F ∈ delSq (ZMod p) N lam, ∃ w ∈ delSq ℤ N lam, map (Int.castRingHom (ZMod p)) w = F := by
    intro F hF
    rw [← span_map_delSq ℤ (ZMod p) (Int.castRingHom (ZMod p))] at hF
    induction hF using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨b, hb, rfl⟩ := hz
      exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
    | smul a y _ hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      obtain ⟨z, rfl⟩ := hsurj a
      refine ⟨z • b, Submodule.smul_mem _ _ hb, ?_⟩
      rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
  have hle : nablaSq ℤ N lam ≤ delSq ℤ N lam ⊔ Ideal.span {(p : ℤ)} • nablaSq ℤ N lam := by
    intro f hf
    have h1 : map (Int.castRingHom (ZMod p)) f ∈ delSq (ZMod p) N lam := by
      rw [hk]; exact Formalism.GradedWeylDivisibility.dualWeylMap _ _ _ N N _ f hf
    obtain ⟨w, hw, hwf⟩ := himg _ h1
    have h2 : (C (p : ℤ) : MvPolynomial (Fin N × Fin N) ℤ) ∣ f - w := by
      rw [C_dvd_iff_zmod, map_sub, hwf, sub_self]
    obtain ⟨u, hu⟩ := h2
    have hw' : w ∈ nablaSq ℤ N lam := Formalism.GradedWeylDivisibility.weylLeDual ℤ N N le_rfl _ (factNatW N lam).1 hw
    have hu' : u ∈ nablaSq ℤ N lam := by
      refine Formalism.GradedWeylDivisibility.dualWeylSat ℤ N N _ (p : ℤ) u (by exact_mod_cast hp.ne_zero) ?_
      rw [smul_eq_C_mul, ← hu]
      exact sub_mem hf hw'
    have e : f = w + (p : ℤ) • u := by rw [smul_eq_C_mul, ← hu]; ring
    rw [e]
    exact Submodule.add_mem_sup hw (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hu')
  obtain ⟨c, hc1, hc⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := Ideal.span {(p : ℤ)}) (N := delSq ℤ N lam) (N' := nablaSq ℤ N lam) (P := nablaSq ℤ N lam)
    (GlobalTheory.WeylDuality.dualWeyl_int_fg N N lam.natW) le_rfl hle
  refine ⟨c, fun hd => ?_, fun f hf => hc (Submodule.smul_mem_pointwise_smul _ _ _ hf)⟩
  have : (p : ℤ) ∣ 1 := by
    have := dvd_sub hd (Ideal.mem_span_singleton.mp hc1)
    simpa using this
  exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
end GlobalTheory.Published
