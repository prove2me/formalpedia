-- Prove2me | solution 1 for GlobalTheory.Dec.GelfSepProof.sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:59:12.227353+00:00
-- url     : https://prove2.me/submissions/d3e1d726-2717-49cc-9609-ae285a19a5b1

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MultisetEq
import Theorems.hex_fe.hex_80.Thm_GlobalTheory_Dec_GelfSepProof_gen
import Theorems.hex_a2.hex_ee.Thm_GlobalTheory_Dec_GelfSepProof_shift_inj
import Theorems.hex_76.hex_d1.Thm_GlobalTheory_Dec_GelfSepProof_exists_perm
import Theorems.hex_de.hex_05.Thm_GlobalTheory_Dec_GelfSepProof_multiset_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open Finset Matrix
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.GelfSepProof
open PowerSeries
namespace GlobalTheory.Dec.GelfSepProof
theorem _root_.solution {n : ℕ} (l l' : Fin n → ℂ) :
    (∀ k, ∑ a, ∑ b, (Formalism.REAL.Amat l ^ k) a b = ∑ a, ∑ b, (Formalism.REAL.Amat l' ^ k) a b) ↔
      ∃ s : Equiv.Perm (Fin n), l' = l ∘ s := by
  have g1 := gen l
  have g2 := gen l'
  constructor
  · intro h
    rw [← funext h] at g2
    apply exists_perm
    apply shift_inj
    rw [Multiset.map_map, Multiset.map_map]
    apply multiset_eq
    apply Polynomial.coe_injective
    have hcoe : ∀ p : Fin n → ℂ, ((∏ a, (1 - Polynomial.C (p a) * Polynomial.X) : Polynomial ℂ) : ℂ⟦X⟧) =
        ∏ a, (1 - C (p a) * X) := by
      intro p
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
      simp
    simp only [Polynomial.coe_mul, hcoe]
    simp only [Function.comp, map_add, map_one]
    rw [← g1, ← g2]
    ring
  · rintro ⟨s, rfl⟩
    have e1 : ∏ a, (1 - C ((l ∘ s) a) * (X : ℂ⟦X⟧)) = ∏ a, (1 - C (l a) * X) :=
      Equiv.prod_comp s (fun a => 1 - C (l a) * (X : ℂ⟦X⟧))
    have e2 : ∏ a, (1 - (C ((l ∘ s) a) + 1) * (X : ℂ⟦X⟧)) = ∏ a, (1 - (C (l a) + 1) * X) :=
      Equiv.prod_comp s (fun a => 1 - (C (l a) + 1) * (X : ℂ⟦X⟧))
    rw [e1, e2, ← g1] at g2
    have hne : ∏ a, (1 - C (l a) * (X : ℂ⟦X⟧)) ≠ 0 := by
      intro h0
      have := congrArg (constantCoeff (R := ℂ)) h0
      simp [map_prod] at this
    have h3 := mul_left_cancel₀ X_ne_zero (sub_right_injective (mul_right_cancel₀ hne g2))
    intro k
    have := congrArg (coeff k) h3
    simpa using this.symm
end GlobalTheory.Dec.GelfSepProof
