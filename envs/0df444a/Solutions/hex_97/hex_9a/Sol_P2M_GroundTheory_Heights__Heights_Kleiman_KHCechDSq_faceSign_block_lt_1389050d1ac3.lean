-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_block_lt_1389050d1ac3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:40:42.77813+00:00
-- url     : https://prove2.me/submissions/9226bbce-d684-49f9-8ed7-490a30238e03

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
import Theorems.hex_c9.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_same_f9972356b433
import Theorems.hex_0e.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_ne_ce3525b63774
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
theorem _root_.solution (I : ∀ k, Finset (ι k)) {k k' : K} (hk : k < k') {i : ι k} (i' : ι k')
    (hi : i ∈ I k) (h2 : 2 ≤ (I k).card) :
    KH.faceSign I k' i' = -KH.faceSign (rem I ⟨k, i⟩) k' i' := by
  have hkm : k ∈ Finset.univ.filter (· < k') := by simp [hk]
  have e1 := Finset.add_sum_erase (Finset.univ.filter (· < k')) (fun l => ((rem I ⟨k, i⟩ l).card - 1)) hkm
  have e2 := Finset.add_sum_erase (Finset.univ.filter (· < k')) (fun l => ((I l).card - 1)) hkm
  have e3 : ∑ l ∈ (Finset.univ.filter (· < k')).erase k, ((rem I ⟨k, i⟩ l).card - 1) =
      ∑ l ∈ (Finset.univ.filter (· < k')).erase k, ((I l).card - 1) :=
    Finset.sum_congr rfl fun l hl => by rw [rem_ne I i (Finset.ne_of_mem_erase hl)]
  have e4 : (rem I ⟨k, i⟩ k).card = (I k).card - 1 := by rw [rem_same, Finset.card_erase_of_mem hi]
  have hoff : ∑ l ∈ Finset.univ.filter (· < k'), ((I l).card - 1) =
      ∑ l ∈ Finset.univ.filter (· < k'), ((rem I ⟨k, i⟩ l).card - 1) + 1 := by omega
  unfold KH.faceSign
  rw [rem_ne I i hk.ne', hoff, ← add_assoc, pow_succ]
  ring
end GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
