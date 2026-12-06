-- Prove2me | solution 1 for GlobalTheory.GoodMetric.ChernSpan.charpolyRev_neg_blockSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:53:36.021524+00:00
-- url     : https://prove2.me/submissions/7a3b4572-d28c-4b49-8f8a-8bbe5b1d8817

import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_80.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyRevNegFinSumBlockDiagonalMatrix
import Theorems.hex_b6.hex_06.Thm_GlobalTheory_GoodMetric_ChernSpan_det_blockSum
import Theorems.hex_d2.hex_7c.Thm_GlobalTheory_GoodMetric_ChernSpan_neg_blockSum
import Theorems.hex_b2.hex_86.Thm_GlobalTheory_GoodMetric_ChernSpan_one_sub_smul_blockSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan
namespace GlobalTheory.GoodMetric.ChernSpan
theorem _root_.solution : ∀ {R : Type} [CommRing R] {M N : ℕ} (a : Matrix (Fin M) (Fin M) R) (b : Matrix (Fin N) (Fin N) R), Matrix.charpolyRev (-(blockSum a b)) = Matrix.charpolyRev (-a) * Matrix.charpolyRev (-b) := by
  intro R _ M N a b
  rw [neg_blockSum, Matrix.charpolyRev, Matrix.charpolyRev, Matrix.charpolyRev, one_sub_smul_blockSum, det_blockSum]
end GlobalTheory.GoodMetric.ChernSpan
