-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresSobA.Frame.contDiffOn_frameA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:16:36.461419+00:00
-- url     : https://prove2.me/submissions/69ed1d11-b17a-4d0a-86b1-dde7a5a00447

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_d7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeRightBasisExpansion
import Theorems.hex_b0.hex_aa.Thm_GlobalTheory_CompanionTheory_PresSobA_Frame_contDiffOn_inverse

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
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA GlobalTheory.CompanionTheory.PresSobA.Frame
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PresSobA.Frame
theorem _root_.solution (p : Bool × Fin n × Fin n) : ContDiffOn ℝ ∞ (frameA p) (GLs n) :=
  ((ContinuousLinearMap.compL ℝ (Mat n) (Mat n) ℝ (coordL p)).comp
    (mulB n)).contDiff.comp_contDiffOn contDiffOn_inverse
end GlobalTheory.CompanionTheory.PresSobA.Frame
