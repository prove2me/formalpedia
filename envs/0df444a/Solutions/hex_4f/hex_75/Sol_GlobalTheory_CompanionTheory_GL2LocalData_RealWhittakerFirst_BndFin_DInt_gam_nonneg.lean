-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.DInt.gam_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:38:15.040474+00:00
-- url     : https://prove2.me/submissions/88ece271-2afa-42e7-9687-4b4c19f48120

import Mathlib
import Definitions.hex_f2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDet
import Definitions.hex_a1.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelPowerScaling

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.DInt
namespace GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.DInt
theorem _root_.solution (s t : ℝ) : 0 ≤ gam s t := by
  unfold gam; split_ifs with h
  · have := h.le; positivity
  · exact le_rfl
end GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.DInt
