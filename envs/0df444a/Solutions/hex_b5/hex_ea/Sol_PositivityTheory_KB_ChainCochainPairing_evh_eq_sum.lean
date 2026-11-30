-- Prove2me | solution 1 for PositivityTheory.KB.ChainCochainPairing.evh_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:01:29.127873+00:00
-- url     : https://prove2.me/submissions/5bdd8972-86d0-4a57-ba64-0e9bdcb5b269

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
import Definitions.hex_27.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_EvhEqSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {G : Type} [Group G]
namespace PositivityTheory.KB.ChainCochainPairing
theorem _root_.solution {m : ℕ} (Φ : (Fin (m + 1) → G) → ℝ) (z : Chn G m) :
    evh Φ z = z.sum fun g r => r * Φ (Fin.partialProd g) := by
  simp [evh, Finsupp.linearCombination_apply, smul_eq_mul]
end PositivityTheory.KB.ChainCochainPairing
