-- Prove2me | solution 2 for PositivityTheory.KB.ChainCochainPairing.evh_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:26:10.510266+00:00
-- url     : https://prove2.me/submissions/175c4246-ff6e-491d-b589-ea5a7ede527e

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
theorem solution {m : ℕ} (Φ : (Fin (m + 1) → G) → ℝ) (z : Chn G m) :
    evh Φ z = z.sum fun g r => r * Φ (Fin.partialProd g) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
