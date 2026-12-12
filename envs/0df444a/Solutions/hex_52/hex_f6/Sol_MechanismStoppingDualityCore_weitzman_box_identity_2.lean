-- Prove2me | solution 2 for MechanismStoppingDualityCore.weitzman_box_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:09:30.428386+00:00
-- url     : https://prove2.me/submissions/ec305c2f-5c70-4bb6-8317-ec9def9da910

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM
import Theorems.hex_d6.hex_62.Thm_MechanismStoppingDualityCore_qAdd_comm
import Theorems.hex_cd.hex_32.Thm_MechanismStoppingDualityCore_qAdd_zero_right
import Theorems.hex_1e.hex_65.Thm_MechanismStoppingDualityCore_qEq_symm
import Theorems.hex_c7.hex_30.Thm_MechanismStoppingDualityCore_qEq_trans
import Theorems.hex_ef.hex_e5.Thm_MechanismStoppingDualityCore_qLeDec_false_iff
import Theorems.hex_98.hex_9a.Thm_MechanismStoppingDualityCore_qLeDec_true_iff
import Theorems.hex_78.hex_df.Thm_MechanismStoppingDualityCore_qSub_add_cancel

open MechanismStoppingDualityCore

theorem solution (v σ : RatQ) :
    qEq v (qAdd (kappa v σ) (qPosPart (qSub v σ))) := by
  unfold kappa qMin qPosPart qMax
  cases h : qLeDec v σ
  · have hLt : qLt σ v := (qLeDec_false_iff v σ).mp h
    have hPos : qLeDec (qSub v σ) qZero = false := by
      apply (qLeDec_false_iff _ _).mpr
      simp only [qLt, qSub, qAdd, qNeg, qZero, Int.natCast_mul] at hLt ⊢; grind
    rw [hPos]
    exact qEq_symm (qEq_trans (qAdd_comm σ (qSub v σ)) (qSub_add_cancel v σ))
  · have hLe : qLe v σ := (qLeDec_true_iff v σ).mp h
    have hNonpos : qLeDec (qSub v σ) qZero = true := by
      apply (qLeDec_true_iff _ _).mpr
      simp only [qLe, qSub, qAdd, qNeg, qZero, Int.natCast_mul] at hLe ⊢; grind
    rw [hNonpos]
    exact qEq_symm (qAdd_zero_right v)
