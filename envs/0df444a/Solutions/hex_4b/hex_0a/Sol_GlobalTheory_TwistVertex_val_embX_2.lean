-- Prove2me | solution 2 for GlobalTheory.TwistVertex.val_embX
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:20.57688+00:00
-- url     : https://prove2.me/submissions/b112db0b-91b5-4aa8-bff1-fa9fdfbf3d39

import Mathlib
import Definitions.hex_21.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FramePositiveSum
import Definitions.hex_e7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstVertexParahoricLevelChainTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum
noncomputable section
open GlobalTheory GlobalTheory.TwistVertex
variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n] {c p : ℕ}
theorem solution (g : GL n k) : (embX c g).val = fromBlocks g.val 0 0 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
