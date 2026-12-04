-- Prove2me | solution 1 for GlobalTheory.EtaleCompletionLift.exists_extension_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:09.618475+00:00
-- url     : https://prove2.me/submissions/5c3f903a-3bfd-4458-a542-f92c02ccf3c1

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Theorems.hex_d3.hex_9c.Thm_GlobalTheory_EtaleCompletionLift_existsUnique_lift_of_isEtaleCompletion
import Theorems.hex_19.hex_67.Thm_GlobalTheory_EtaleCompletionLift_isNilpotent_ker
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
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
open IsLocalRing GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.EtaleCompletionLift
namespace GlobalTheory.EtaleCompletionLift
theorem _root_.solution {O S : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] {φ : O →+* S} (het : IsEtaleCompletion φ)
    (hun : ((residue S).comp φ).FormallyUnramified) {E C : Type} [CommRing E] [CommRing C] (m : Ideal E)
    [IsAdicComplete m E] (ψ : O →+* E) (h1 : (maximalIdeal O).map ψ ≤ m) (v : E →+* C) (hs : Function.Surjective v)
    (hv : RingHom.ker v = m) (u : S →+* C) (hc : u.comp φ = v.comp ψ) :
    ∃ b : S →+* E, b.comp φ = ψ ∧ v.comp b = u := by
  have hle : ∀ n : ℕ, m ^ (n + 1) ≤ RingHom.ker v := fun n => (Ideal.pow_le_self n.succ_ne_zero).trans hv.ge
  obtain ⟨w, hw⟩ : ∃ w : ∀ n : ℕ, E ⧸ m ^ (n + 1) →+* C, ∀ n x, w n (Ideal.Quotient.mk _ x) = v x :=
    ⟨fun n => Ideal.Quotient.lift _ v fun a ha => hle n ha, fun n x => Ideal.Quotient.lift_mk _ _ _⟩
  have hws : ∀ n, Function.Surjective (w n) := fun n y => by
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨_, hw n x⟩
  have key : ∀ n, ∃! F : S →+* E ⧸ m ^ (n + 1),
      F.comp φ = (Ideal.Quotient.mk _).comp ψ ∧ (w n).comp F = u := fun n => by
    refine existsUnique_lift_of_isEtaleCompletion het hun n _ (fun x hx => ?_) _ (hws n)
      (isNilpotent_ker hv n _ (hw n)) _ ?_
    · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.pow_right_mono h1 _ ?_
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hx
    · ext x
      rw [hc, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hw]
  choose F hF hU using key
  have hF1 : ∀ n x, F n (φ x) = Ideal.Quotient.mk _ (ψ x) := fun n x => RingHom.congr_fun (hF n).1 x
  have hF2 : ∀ n x, w n (F n x) = u x := fun n x => RingHom.congr_fun (hF n).2 x
  have ha : StrictMono (fun n : ℕ => n + 1) := strictMono_id.add_const 1
  have hcomp : ∀ {k : ℕ}, (Ideal.Quotient.factorPow m (ha.monotone k.le_succ)).comp (F (k + 1)) = F k := by
    intro k
    refine hU k _ ⟨RingHom.ext fun x => ?_, RingHom.ext fun x => ?_⟩
    · simp only [RingHom.comp_apply, hF1, Ideal.Quotient.factor_mk]
    · rw [← hF2 (k + 1), RingHom.comp_apply, RingHom.comp_apply]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (F (k + 1) x)
      rw [← hy, hw]
      exact (congrArg (w k) (Ideal.Quotient.factor_mk _ y)).trans (hw k y)
  obtain ⟨b, hb⟩ : ∃ b : S →+* E, ∀ n x, Ideal.Quotient.mk (m ^ (n + 1)) (b x) = F n x :=
    ⟨_, fun n x => IsAdicComplete.StrictMono.mk_liftRingHom m ha F hcomp x⟩
  refine ⟨b, ?_, ?_⟩
  · apply DFunLike.coe_injective
    apply IsHausdorff.StrictMono.funext' m ha
    intro n x
    exact (hb n _).trans (hF1 n x)
  · ext x
    rw [RingHom.comp_apply, ← hw 0, hb, hF2]
end GlobalTheory.EtaleCompletionLift
