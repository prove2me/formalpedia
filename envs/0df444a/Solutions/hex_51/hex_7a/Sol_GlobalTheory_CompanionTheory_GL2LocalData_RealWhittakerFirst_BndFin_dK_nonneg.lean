-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.dK_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:42.423065+00:00
-- url     : https://prove2.me/submissions/2af3594e-3b1c-4461-ae0c-85fd4694fee7

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
import Definitions.hex_f2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex
open Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin
namespace GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin
theorem _root_.solution (β K : ℝ) {N : ℝ} (hN : 0 ≤ N) (d : ℝ) : 0 ≤ dK β K N d := by
  unfold dK; split_ifs with h
  · have := h.le; positivity
  · exact le_rfl
end GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin
