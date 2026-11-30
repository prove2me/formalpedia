-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev.isOpen_GLs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:28:51.885476+00:00
-- url     : https://prove2.me/submissions/f724b514-a160-49bd-bed4-d29374e4aabb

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
theorem _root_.solution (n : ℕ) : IsOpen (GLs n) := by
  have hc : Continuous (fun g : Mat n => g.det) := Continuous.matrix_det continuous_id
  exact isOpen_ne.preimage hc
end GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev
