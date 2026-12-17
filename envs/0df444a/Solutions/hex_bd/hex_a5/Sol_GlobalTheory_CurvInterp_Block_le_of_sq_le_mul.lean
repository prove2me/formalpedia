-- Prove2me | solution 1 for GlobalTheory.CurvInterp.Block.le_of_sq_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:14:51.039485+00:00
-- url     : https://prove2.me/submissions/d7304dc5-d9cb-428c-b83e-455d5da87c1b

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_3e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricBoundPuncturedPolydiscStatement
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_8c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricGramMatrixLocalHolomorphicImPart
import Definitions.hex_1b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionMatrixGramOperatorNormLe
import Definitions.hex_e0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulInvMulPosSemidefUniformBound
import Definitions.hex_c5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurComplementBlockQuadraticLowerBound
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp GlobalTheory.CurvInterp.Block
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
namespace GlobalTheory.CurvInterp.Block
theorem _root_.solution {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 ≤ c * x) : x ≤ c := by
  rcases hx.eq_or_lt with h0 | h0
  · rwa [← h0]
  · nlinarith
end GlobalTheory.CurvInterp.Block
