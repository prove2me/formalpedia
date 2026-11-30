-- Prove2me | solution 1 for GlobalTheory.BlockComplement.hasTrace_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:16:59.256147+00:00
-- url     : https://prove2.me/submissions/62245188-5ce7-4e49-901a-ba171ffe0ddb

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CongruenceMaxGalois
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
import Definitions.hex_c5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixOfSaturated
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Theorems.hex_01.hex_b2.Thm_GlobalTheory_BlockComplement_normV_ne_zero
import Theorems.hex_bc.hex_c0.Thm_GlobalTheory_BlockComplement_HasTrace_congr
import Theorems.hex_fa.hex_f5.Thm_GlobalTheory_BlockComplement_HasTrace_list_sum
import Theorems.hex_47.hex_49.Thm_GlobalTheory_BlockComplement_HasTrace_twist
import Theorems.hex_eb.hex_98.Thm_GlobalTheory_BlockComplement_continuous_epsBar
import Theorems.hex_47.hex_37.Thm_GlobalTheory_BlockComplement_ae_epsBar
import Theorems.hex_c9.hex_69.Thm_GlobalTheory_BlockComplement_continuous_chiBar
import Theorems.hex_be.hex_fd.Thm_GlobalTheory_BlockComplement_ae_chiBar
import Theorems.hex_ac.hex_49.Thm_GlobalTheory_BlockComplement_sumEig_tw
import Theorems.hex_2a.hex_08.Thm_GlobalTheory_BlockComplement_hasTrace_cusp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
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
open GlobalTheory GlobalTheory.BlockComplement
open GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
variable (D : D7)
variable {D}
namespace GlobalTheory.BlockComplement
theorem _root_.solution (hG : GaloisRepsCusp D) (i : D.nd.Loc) (hμ : D.naut.csd (muEta D.naut i))
    (hμ' : ∀ τ, ∀ z ∈ D.naut.infG (muEta D.naut i) τ,
      ∃ k : ℤ, z = (k : ℂ) + ((D.R.nV : ℂ) - (D.R.t : ℕ)) / 2)
    (p : Part D.naut.CG) (ha : 1 ≤ p.a) (hc : D.naut.csd p.π)
    (hp : ∀ τ, (D.naut.infG p.π τ).Nodup ∧
      ∀ z ∈ D.naut.infG p.π τ, ∃ k : ℤ, z = (k : ℂ) + ((D.R.nV : ℂ) - p.d) / 2) :
    HasTrace D.naut i fun w =>
      sumPart D.naut p w * ((normV w : ℕ) : ℂ) ^ ((((1 - (D.R.nV : ℝ)) / 2 : ℝ)) : ℂ) := by
  simp only [sumPart, ← List.sum_map_mul_right]
  refine HasTrace.list_sum _ _ fun k _ => ?_
  obtain ⟨u, hu⟩ : ∃ u : ℕ, D.R.nV = D.R.t + 2 * u + 1 := by
    obtain ⟨a, h1⟩ := D.R.k_even
    obtain ⟨b, h2⟩ := D.R.m_even
    have := D.R.two_le_m
    exact ⟨a + b - 1, by unfold Ranks.nV Ranks.r; omega⟩
  have hu' : (D.R.nV : ℂ) = D.R.t + 2 * u + 1 := by exact_mod_cast hu
  obtain ⟨e, he | he⟩ := Int.even_or_odd' ((p.a : ℤ) + p.d - D.R.nV)
  · have he' : (p.a : ℂ) + p.d - D.R.nV = 2 * e := by exact_mod_cast he
    have hr : D.naut.ralg (D.naut.tw p.π (muEta D.naut i)) := by
      rw [D.naut.ralg_def]
      intro τ
      obtain ⟨s, hs⟩ := Multiset.card_eq_one.1 (D.naut.infG_card (muEta D.naut i) τ)
      obtain ⟨k₀, hk₀⟩ := hμ' τ s (by simp [hs])
      rw [D.naut.infG_tw _ _ τ s hs]
      refine ⟨(hp τ).1.map (add_left_injective s), fun z hz => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨k₁, hk₁⟩ := (hp τ).2 y hy
      refine ⟨k₁ + k₀ + u + 1 - e, ?_⟩
      push_cast
      linear_combination hk₁ + hk₀ + (1 / 2 : ℂ) * hu' - (1 / 2 : ℂ) * he'
    refine (((hasTrace_cusp hG i ha _ (D.naut.csd_tw _ _ hμ hc) hr).twist _ (continuous_chiBar 1)
      (ae_chiBar D.naut i) (-1)).twist _ continuous_epsBar (ae_epsBar D.naut i) (e - u - 1 - k)).congr ?_
    filter_upwards [sumEig_tw p.π (muEta D.naut i)] with w h _
    have hq := normV_ne_zero w
    rw [h.2, zpow_neg_one, mul_inv, ← Complex.cpow_neg, ← Complex.cpow_intCast, mul_assoc (sumEig _ p.π w) (_ ^ _),
      ← Complex.cpow_add _ _ hq]
    have : ∀ a m x y z : ℂ, m ≠ 0 → a * m * x * (m⁻¹ * y) * z = a * (x * y * z) := by
      intro a m x y z hm
      field_simp
    rw [this _ _ _ _ _ h.1, ← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
    congr 2
    push_cast
    linear_combination (1 / 2 : ℂ) * hu' - (1 / 2 : ℂ) * he'
  · have he' : (p.a : ℂ) + p.d - D.R.nV = 2 * e + 1 := by exact_mod_cast he
    have hr : D.naut.ralg p.π := by
      rw [D.naut.ralg_def]
      refine fun τ => ⟨(hp τ).1, fun z hz => ?_⟩
      obtain ⟨k₁, hk₁⟩ := (hp τ).2 z hz
      refine ⟨k₁ - e, ?_⟩
      push_cast
      linear_combination hk₁ - (1 / 2 : ℂ) * he'
    refine ((hasTrace_cusp hG i ha _ hc hr).twist _ continuous_epsBar (ae_epsBar D.naut i) (e - k)).congr ?_
    refine Filter.Eventually.of_forall fun w _ => ?_
    have hq := normV_ne_zero w
    rw [← Complex.cpow_intCast, mul_assoc, mul_assoc, ← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
    congr 2
    push_cast
    linear_combination - (1 / 2 : ℂ) * he'
end GlobalTheory.BlockComplement
