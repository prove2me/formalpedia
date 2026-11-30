-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.TieModel.charFrame_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:18:35.425632+00:00
-- url     : https://prove2.me/submissions/155987bd-df0c-4fab-b762-e64591b04e41

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_36.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_8e.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ReferenceTupleNeBaseTuple
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fe.hex_3a.Thm_GlobalTheory_Mem_Chr_IsEtaT_sq_chiPsi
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.TieModel
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace GlobalTheory.Mem.Chr.TieModel
theorem _root_.solution (D : D7) (hη : EtaTExists D.host)
    (hμ : ∀ P W j, Mu0Exists (H := D.host) P W (eExp D j) j.1)
    (hδ : DeltaExists (H := D.host) D.host.pde) (hδ' : DeltaExists (H := D.host) D.host.pde') : Nonempty (CharFrame D) := by
  have hP : ∀ k, ∃ p : HeightOneSpectrum (𝓞 D.host.K), ((D.host.g k : ℕ) : 𝓞 D.host.K) ∈ p.asIdeal := by
    intro k
    have hg := D.host.g_prime k
    have hnu : ¬ IsUnit ((D.host.g k : ℕ) : 𝓞 D.host.K) := by
      intro hu
      have h1 : IsUnit (algebraMap ℤ (𝓞 D.host.K) (D.host.g k : ℤ)) := by simpa using hu
      have h2 := (isUnit_map_iff (algebraMap ℤ (𝓞 D.host.K)) _).1 h1
      rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at h2
      exact hg.ne_one h2
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {((D.host.g k : ℕ) : 𝓞 D.host.K)})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have hmem := hle (Ideal.mem_span_singleton_self _)
    refine ⟨⟨M, hM.isPrime, ?_⟩, hmem⟩
    rintro rfl
    exact hg.ne_zero (by exact_mod_cast (Ideal.mem_bot.1 hmem))
  have hW : ∀ k, ∃ f : (ZMod (D.host.g k))ˣ →* ℂˣ, Function.Injective f := by
    intro k
    haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    obtain ⟨e⟩ : Nonempty ((ZMod (D.host.g k))ˣ ≃* rootsOfUnity (Nat.card (ZMod (D.host.g k))ˣ) ℂ) := by
      haveI : NeZero (Nat.card (ZMod (D.host.g k))ˣ) := ⟨Nat.card_pos.ne'⟩
      exact ⟨mulEquivOfCyclicCardEq (by
        first
        | exact (Complex.card_rootsOfUnity _).symm
        | exact (HasEnoughRootsOfUnity.natCard_rootsOfUnity ℂ _).symm)⟩
    exact ⟨(rootsOfUnity _ ℂ).subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective⟩
  choose pb hpb using hP
  choose om hom using hW
  choose mu hmu using hμ ⟨pb, hpb⟩ ⟨om, hom⟩
  obtain ⟨η, hη⟩ := hη
  obtain ⟨δ, hδ⟩ := hδ
  obtain ⟨δ', hδ'⟩ := hδ'
  exact ⟨⟨⟨pb, hpb⟩, ⟨om, hom⟩, mu, η, η * η, δ, δ', hmu, hη, hη.sq_chiPsi, hδ, hδ'⟩⟩
end GlobalTheory.Mem.Chr.TieModel
