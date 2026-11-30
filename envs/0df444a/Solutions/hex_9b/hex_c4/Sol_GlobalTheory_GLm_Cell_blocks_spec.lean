-- Prove2me | solution 1 for GlobalTheory.GLm.Cell.blocks_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:33:24.589656+00:00
-- url     : https://prove2.me/submissions/eeb9baa2-387d-4c88-bfcb-5fd35cf914ca

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
import Theorems.hex_05.hex_1c.Thm_GlobalTheory_GLm_Cell_mt_ext
import Theorems.hex_dd.hex_40.Thm_GlobalTheory_GLm_Cell_entN_tl
import Theorems.hex_95.hex_0d.Thm_GlobalTheory_GLm_Cell_entN_br
import Theorems.hex_3c.hex_cf.Thm_GlobalTheory_GLm_Cell_entN_cj
import Theorems.hex_08.hex_bf.Thm_GlobalTheory_GLm_Cell_entN_bM
import Theorems.hex_1b.hex_cb.Thm_GlobalTheory_GLm_Cell_sig_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_87.hex_29.Thm_GlobalTheory_GLm_ParBasic_inPar_iff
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
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.Cell
theorem _root_.solution {p q r s : ℕ} {M : Mt g (p + q + (r + s))} (h : InPar (p + q) M)
    (h' : InPar (p + r) (cj (p + r) (p + q) p M)) :
    Ov p q (tl (p + q) M) (tl p M) (br p q M) ∧
    Ov r s (br (p + q) (r + s) M) (br (p + q) r M) (br (p + q + r) s M) ∧
    Ov p r (tl (p + r) (cj (p + r) (p + q) p M)) (tl p M) (br (p + q) r M) ∧
    Ov q s (br (p + r) (q + s) (cj (p + r) (p + q) p M)) (br p q M) (br (p + q + r) s M) ∧
    bM p q r s (tl (p + q) M) (br (p + q) (r + s) M) (tl (p + r) (cj (p + r) (p + q) p M))
      (br (p + r) (q + s) (cj (p + r) (p + q) p M)) (cor p q r s M) = M := by
  have hc : ∀ u v u' v', u < p + q + (r + s) → v < p + q + (r + s) →
      ((u < p ∧ u' = u) ∨ (p ≤ u ∧ u < p + r ∧ u' = u + q) ∨ (p + r ≤ u ∧ u < p + r + q ∧ u' + r = u) ∨
        (p + r + q ≤ u ∧ u' = u)) →
      ((v < p ∧ v' = v) ∨ (p ≤ v ∧ v < p + r ∧ v' = v + q) ∨ (p + r ≤ v ∧ v < p + r + q ∧ v' + r = v) ∨
        (p + r + q ≤ v ∧ v' = v)) → entN (cj (p + r) (p + q) p M) u v = entN M u' v' := by
    intro u v u' v' hu hv cu cv
    obtain ⟨u'', hu', cu'⟩ := sig_cases p q r u
    obtain ⟨v'', hv', cv'⟩ := sig_cases p q r v
    rw [entN_cj _ _ _ _ hu hv, hu', hv']
    congr 1 <;> omega
  rw [inPar_iff] at h h'
  have z₁ : ∀ u v, v < p → p ≤ u → u < p + q → entN M u v = 0 := fun u v _ _ _ => by
    rw [← hc (u + r) v u v (by omega) (by omega) (by omega) (by omega)]; apply h' <;> omega
  have z₂ : ∀ u v, p + q ≤ v → v < p + q + r → p ≤ u → u < p + q → entN M u v = 0 := fun u v _ _ _ _ => by
    rw [← hc (u + r) (v - q) u v (by omega) (by omega) (by omega) (by omega)]; apply h' <;> omega
  have z₃ : ∀ u v, p + q ≤ v → v < p + q + r → p + q + r ≤ u → u < p + q + (r + s) → entN M u v = 0 :=
    fun u v _ _ _ _ => by
    rw [← hc u (v - q) u v (by omega) (by omega) (by omega) (by omega)]; apply h' <;> omega
  refine ⟨⟨(inPar_iff _).2 ?_, mt_ext ?_, mt_ext ?_⟩, ⟨(inPar_iff _).2 ?_, mt_ext ?_, mt_ext ?_⟩,
    ⟨(inPar_iff _).2 ?_, mt_ext ?_, mt_ext ?_⟩, ⟨(inPar_iff _).2 ?_, mt_ext ?_, mt_ext ?_⟩, mt_ext ?_⟩
  · intro u v _ _ _
    rw [entN_tl _ (by omega) (by omega)]; apply z₁ <;> omega
  · intro u v hu hv
    rw [entN_tl _ hu hv, entN_tl _ hu hv, entN_tl _ (by omega) (by omega)]
  · intro u v hu hv
    rw [entN_br _ hu hv, entN_br _ hu hv, entN_tl _ (by omega) (by omega)]
  · intro u v _ _ _
    rw [entN_br _ (by omega) (by omega)]; apply z₃ <;> omega
  · intro u v hu hv
    rw [entN_tl _ hu hv, entN_br _ hu hv, entN_br _ (by omega) (by omega)]
  · intro u v hu hv
    rw [entN_br _ hu hv, entN_br _ hu hv, entN_br _ (by omega) (by omega)]
    congr 1 <;> omega
  · intro u v _ _ _
    rw [entN_tl _ (by omega) (by omega), hc u v (u + q) v (by omega) (by omega) (by omega) (by omega)]
    apply h <;> omega
  · intro u v hu hv
    rw [entN_tl _ hu hv, entN_tl _ hu hv, entN_tl _ (by omega) (by omega)]
    apply hc <;> omega
  · intro u v hu hv
    rw [entN_br _ hu hv, entN_br _ hu hv, entN_tl _ (by omega) (by omega)]
    apply hc <;> omega
  · intro u v _ _ _
    rw [entN_br _ (by omega) (by omega),
      hc _ _ (p + r + u) (p + v) (by omega) (by omega) (by omega) (by omega)]
    apply h <;> omega
  · intro u v hu hv
    rw [entN_tl _ hu hv, entN_br _ hu hv, entN_br _ (by omega) (by omega)]
    apply hc <;> omega
  · intro u v hu hv
    rw [entN_br _ hu hv, entN_br _ hu hv, entN_br _ (by omega) (by omega)]
    apply hc <;> omega
  · intro u v hu hv
    rw [entN_bM _ _ _ _ _ hu hv, bld]
    split_ifs
    · rw [entN_tl _ (by omega) (by omega)]
    · rw [entN_tl _ (by omega) (by omega)]; apply hc <;> omega
    · rw [entR, dif_pos ⟨by omega, by omega⟩, cor]; congr 1; simp only; omega
    · symm; apply z₂ <;> omega
    · rw [entN_br _ (by omega) (by omega)]; apply hc <;> omega
    · symm; apply h <;> omega
    · rw [entN_br _ (by omega) (by omega)]; congr 1 <;> omega
end GlobalTheory.GLm.Cell
