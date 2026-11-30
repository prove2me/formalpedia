-- Prove2me | solution 1 for GlobalTheory.LoopV.Cell.ptEntry_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:33:55.28223+00:00
-- url     : https://prove2.me/submissions/ba10f668-b85e-45f3-ad25-c399f54b9626

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.Cell
theorem _root_.solution (bs : List (K × ℕ)) (h : ∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) :
    ∃ f : ℕ → ℕ, ∀ i, i < (bs.map Prod.snd).sum → f i < (bs.map Prod.snd).sum ∧ f (f i) = i ∧
      ptEntry bs i (f i) ≠ 0 ∧ ∀ j, j ≠ f i → ptEntry bs i j = 0 := by
  induction bs with
  | nil => exact ⟨id, fun i hi => by simp at hi⟩
  | cons b bs ih =>
    obtain ⟨t, s⟩ := b
    have hb : t ≠ 0 ∧ 1 ≤ s := h (t, s) (by simp)
    obtain ⟨g, hg⟩ := ih (fun b hb' => h b (List.mem_cons_of_mem _ hb'))
    refine ⟨fun i => if i < s then s - 1 - i else s + g (i - s), fun i hi => ?_⟩
    simp only [List.map_cons, List.sum_cons] at hi ⊢
    by_cases his : i < s
    · have e1 : (if i < s then s - 1 - i else s + g (i - s)) = s - 1 - i := if_pos his
      have e2 : (if s - 1 - i < s then s - 1 - (s - 1 - i) else s + g (s - 1 - i - s)) = i := by
        rw [if_pos (show s - 1 - i < s by omega)]; omega
      rw [e1, e2]
      refine ⟨by omega, rfl, ?_, fun j hj => ?_⟩
      · simp only [ptEntry]
        rw [if_pos (show i < s ∧ s - 1 - i < s by omega), if_pos (show i + (s - 1 - i) + 1 = s by omega)]
        exact hb.1
      · simp only [ptEntry]
        by_cases hjs : j < s
        · rw [if_pos (show i < s ∧ j < s from ⟨his, hjs⟩), if_neg (show ¬ (i + j + 1 = s) by omega)]
        · rw [if_neg (show ¬ (i < s ∧ j < s) by omega), if_neg (show ¬ (s ≤ i ∧ s ≤ j) by omega)]
    · have hi' : i - s < (bs.map Prod.snd).sum := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hg (i - s) hi'
      have e1 : (if i < s then s - 1 - i else s + g (i - s)) = s + g (i - s) := if_neg his
      have e2 : (if s + g (i - s) < s then s - 1 - (s + g (i - s)) else s + g (s + g (i - s) - s)) = i := by
        rw [if_neg (show ¬ (s + g (i - s) < s) by omega), Nat.add_sub_cancel_left, h2]; omega
      rw [e1, e2]
      refine ⟨by omega, rfl, ?_, fun j hj => ?_⟩
      · simp only [ptEntry]
        rw [if_neg (show ¬ (i < s ∧ s + g (i - s) < s) by omega),
          if_pos (show s ≤ i ∧ s ≤ s + g (i - s) by omega), Nat.add_sub_cancel_left]
        exact h3
      · simp only [ptEntry]
        by_cases hjs : j < s
        · rw [if_neg (show ¬ (i < s ∧ j < s) by omega), if_neg (show ¬ (s ≤ i ∧ s ≤ j) by omega)]
        · rw [if_neg (show ¬ (i < s ∧ j < s) by omega), if_pos (show s ≤ i ∧ s ≤ j by omega)]
          exact h4 (j - s) (by omega)
end GlobalTheory.LoopV.Cell
