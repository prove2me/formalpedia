-- Prove2me | solution 2 for PositivityTheory.KB.ChainCochainPairing.cob_eq_dC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:16:31.009656+00:00
-- url     : https://prove2.me/submissions/d069ed8e-3be2-49bf-8981-5458e98fa4b2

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
theorem solution {Y : Type} {m : ℕ} (F : (Fin (m + 1) → Y) → ℝ) : cob F = dC F := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
