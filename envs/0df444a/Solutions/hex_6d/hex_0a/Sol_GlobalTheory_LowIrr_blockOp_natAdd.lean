-- Prove2me | solution 1 for GlobalTheory.LowIrr.blockOp_natAdd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:32:48.894901+00:00
-- url     : https://prove2.me/submissions/019c6686-853e-4e4c-9d29-02c25e255458

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_84.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighest
import Theorems.hex_12.hex_d6.Thm_GlobalTheory_LowIrr_rowOp_zyW_natAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowIrr
theorem solution (P Q R S : ℕ) (c d : Fin S) :
    blockOp P Q R S (Fin.natAdd R c) (Fin.natAdd R d) = GlobalTheory.Capelli.rowOp ℂ (yS P Q R S) c d := by
  rw [blockOp, if_pos (by simp), rowOp_zyW_natAdd]
