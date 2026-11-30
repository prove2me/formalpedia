-- Prove2me | solution 1 for GlobalTheory.T.inertPrimeLossBound_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:52:03.223126+00:00
-- url     : https://prove2.me/submissions/ac22ff91-c56f-4e81-9acc-c1955a2cac68

import Mathlib
import Definitions.hex_9b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimesLossLogSumAdmissible
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_bb.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimesLossLogSumAdmissibleStatement
import Theorems.hex_0a.hex_e0.Thm_GlobalTheory_InertLossAdm_inertPrimes_loss_log_sum_admissible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x, Formalism.MainNotions.WeightDegreeSizes.InertPrimeLossBound (Fm.D x i) (Fm.L x i) Fm.GK Fm.cX.err C := by
  first | exact @GlobalTheory.InertLossAdm.inertPrimes_loss_log_sum_admissible | exact GlobalTheory.InertLossAdm.inertPrimes_loss_log_sum_admissible | (intros; apply GlobalTheory.InertLossAdm.inertPrimes_loss_log_sum_admissible <;> assumption)
end _root_.GlobalTheory.T
