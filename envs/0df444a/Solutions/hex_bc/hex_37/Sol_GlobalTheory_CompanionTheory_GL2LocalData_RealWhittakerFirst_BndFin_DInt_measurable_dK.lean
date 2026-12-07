-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.DInt.measurable_dK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:38:47.267195+00:00
-- url     : https://prove2.me/submissions/f103e057-b9e5-4322-8749-56780d3be5f4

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
theorem _root_.solution (β K N : ℝ) : Measurable (dK β K N) := by
  unfold dK
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
end GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.DInt
