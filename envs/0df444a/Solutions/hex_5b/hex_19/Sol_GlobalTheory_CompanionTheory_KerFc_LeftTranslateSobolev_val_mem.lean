-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev.val_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:31:02.497283+00:00
-- url     : https://prove2.me/submissions/5bd7d3fa-a9f5-4d3e-9dde-5996651178a4

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_8d.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateSobolev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev
theorem _root_.solution (x : G n) : x.val ∈ GLs n := by
  have h := (Matrix.isUnit_iff_isUnit_det _).1 x.isUnit
  exact h.ne_zero
end GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev
