-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_unique_shift_mem_7dcef8a9619e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:04:52.074145+00:00
-- url     : https://prove2.me/submissions/c4c6bc26-52de-4d72-a747-2ecf20e091e6

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference
import Theorems.hex_bf.hex_ee.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_relIndex_mul_eq_absNorm_0c7f16493edd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
theorem _root_.solution {𝔠 𝔟 : Ideal (𝓞 F)} (hb : 𝔟 ≠ ⊥) (hl : (Ideal.absNorm 𝔠).Prime) {x v : 𝓞 F}
    (hx : x ∈ 𝔟) (hv : v ∈ 𝔟) (hv' : v ∉ 𝔠 * 𝔟) :
    ∃ e₀ < Ideal.absNorm 𝔠, ∀ e < Ideal.absNorm 𝔠, (x + (e : 𝓞 F) * v ∈ 𝔠 * 𝔟 ↔ e = e₀) := by
  classical
  haveI : Fact (Ideal.absNorm 𝔠).Prime := ⟨hl⟩
  let B := 𝔟.toAddSubgroup
  let H : AddSubgroup B := (𝔠 * 𝔟).toAddSubgroup.addSubgroupOf B
  have hcard : Nat.card (B ⧸ H) = Ideal.absNorm 𝔠 := relIndex_mul_eq_absNorm 𝔠 𝔟 hb
  haveI : Finite (B ⧸ H) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hl.ne_zero)
  let X : B := ⟨x, hx⟩
  let V : B := ⟨v, hv⟩
  have hz : ∀ z : B, (z : B ⧸ H) = 0 ↔ (z : 𝓞 F) ∈ 𝔠 * 𝔟 := fun z => by
    rw [QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_addSubgroupOf
  have hV : (V : B ⧸ H) ≠ 0 := fun h => hv' ((hz V).1 h)
  have hord : addOrderOf (V : B ⧸ H) = Ideal.absNorm 𝔠 :=
    addOrderOf_eq_prime (by rw [← hcard]; exact card_nsmul_eq_zero') hV
  have hmem : -(X : B ⧸ H) ∈ AddSubgroup.zmultiples (V : B ⧸ H) := mem_zmultiples_of_prime_card hcard hV
  rw [← mem_multiples_iff_mem_zmultiples, mem_multiples_iff_mem_range_addOrderOf, hord] at hmem
  obtain ⟨e₀, he₀, h₀⟩ := Finset.mem_image.1 hmem
  have he₀' := Finset.mem_range.1 he₀
  refine ⟨e₀, he₀', fun e he => ?_⟩
  have hc : x + (e : 𝓞 F) * v = ((X + e • V : B) : 𝓞 F) := by simp [X, V, nsmul_eq_mul]
  rw [hc, ← hz]
  have hq : ((X + e • V : B) : B ⧸ H) = (X : B ⧸ H) + e • (V : B ⧸ H) := rfl
  have hX : (X : B ⧸ H) = -(e₀ • (V : B ⧸ H)) := by
    have h₀' : e₀ • (V : B ⧸ H) = -(X : B ⧸ H) := h₀
    rw [h₀', neg_neg]
  rw [hq, hX, neg_add_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  exact nsmul_injOn_Iio_addOrderOf (by simpa [hord] using he) (by simpa [hord] using he₀') h.symm
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
