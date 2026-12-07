-- Prove2me | solution 2 for GlobalTheory.StepData.mem_prX
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:24.065672+00:00
-- url     : https://prove2.me/submissions/28c56216-afe3-420a-baf8-0340c1328d13

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n] {c : ℕ}
theorem solution {C : Subgroup (GL (n ⊕ Fin c) k)} {g : GL n k} :
    g ∈ prX C ↔ ∃ u ∈ N k n c 1, u * embX c g ∈ C := by 
  exact Iff.rfl
