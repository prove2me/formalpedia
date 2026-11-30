-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_contr_wedge_eab1e843d412
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:30:53.225566+00:00
-- url     : https://prove2.me/submissions/fced7785-5ced-487c-9e78-2ecd39f38e6b

import Mathlib
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
import Theorems.hex_4e.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_kosSign_mul_self_cast_71bb3849236f
import Theorems.hex_88.hex_46.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_kosSign_swap_c04380101e52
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
variable {L : Type*} [CommRing L] {R : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
theorem _root_.solution (v w : Fin R → L) (F : Finset (Fin R) → L) (J : Finset (Fin R)) :
    contr w (wedge v F) J + wedge v (contr w F) J = (∑ j, v j * w j) * F J := by
  have h1 : contr w (wedge v F) J = ∑ j, ∑ k, (if j ∈ J then 0 else if k ∈ insert j J then
      (kosSign J j : L) * (w j * ((kosSign ((insert j J).erase k) k : L) * (v k * F ((insert j J).erase k))))
      else 0) := by
    unfold contr wedge
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · simp
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
  have h2 : wedge v (contr w F) J = ∑ j, ∑ k, (if k ∈ J then (if j ∈ J.erase k then 0 else
      (kosSign (J.erase k) k : L) * (v k * ((kosSign (J.erase k) j : L) * (w j * F (insert j (J.erase k))))))
      else 0) := by
    unfold contr wedge
    rw [Finset.sum_comm (f := fun j k => (if k ∈ J then (if j ∈ J.erase k then 0 else
      (kosSign (J.erase k) k : L) * (v k * ((kosSign (J.erase k) j : L) * (w j * F (insert j (J.erase k))))))
      else 0))]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · simp
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
  · by_cases hj : j ∈ J
    · rw [if_pos hj, if_pos hj, if_neg (Finset.notMem_erase j J), Finset.insert_erase hj, zero_add]
      linear_combination (v j * w j * F J) * kosSign_mul_self_cast (L := L) (J.erase j) j
    · rw [if_neg hj, if_pos (Finset.mem_insert_self j J), Finset.erase_insert hj, if_neg hj, add_zero]
      linear_combination (v j * w j * F J) * kosSign_mul_self_cast (L := L) J j
  · intro k _ hkj
    by_cases hj : j ∈ J
    · rw [if_pos hj, zero_add]
      split_ifs with hk hjk
      · rfl
      · exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hkj, hj⟩) hjk
      · rfl
    · rw [if_neg hj]
      by_cases hk : k ∈ J
      · have hjk : j ∉ J.erase k := fun h => hj (Finset.mem_of_mem_erase h)
        rw [if_pos (Finset.mem_insert_of_mem hk), if_pos hk, if_neg hjk,
          Finset.erase_insert_of_ne (Ne.symm hkj)]
        have hs := congrArg (Int.cast : ℤ → L) (kosSign_swap hj hk (Ne.symm hkj))
        push_cast at hs
        linear_combination (w j * v k * F (insert j (J.erase k))) * hs
      · have hk' : k ∉ insert j J := by simp [Finset.mem_insert, hkj, hk]
        rw [if_neg hk', if_neg hk, add_zero]
  · intro h; exact absurd (Finset.mem_univ j) h
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
