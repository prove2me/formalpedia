-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveSpd.IntDeriv.continuous_val_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:07:19.994028+00:00
-- url     : https://prove2.me/submissions/99dcf157-6a7e-4450-a59e-194dda7ddd92

import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_06.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivIntegralCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace Topology
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.IntDeriv
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveSpd.IntDeriv
theorem _root_.solution : Continuous (fun y : G n => (y.val : Mat n)) := Units.continuous_val
end GlobalTheory.CompanionTheory.WaveSpd.IntDeriv
