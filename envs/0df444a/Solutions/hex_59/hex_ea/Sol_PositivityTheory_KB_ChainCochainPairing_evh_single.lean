-- Prove2me | solution 1 for PositivityTheory.KB.ChainCochainPairing.evh_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:05:43.872669+00:00
-- url     : https://prove2.me/submissions/87f9fa44-b847-46fa-909f-6f63c61c0eaa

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
theorem _root_.solution {m : ℕ} (Φ : (Fin (m + 1) → G) → ℝ) (g : Fin m → G) (r : ℝ) :
    evh Φ (Finsupp.single g r) = r * Φ (Fin.partialProd g) := by
  simp [evh, Finsupp.linearCombination_single, smul_eq_mul]
end PositivityTheory.KB.ChainCochainPairing
