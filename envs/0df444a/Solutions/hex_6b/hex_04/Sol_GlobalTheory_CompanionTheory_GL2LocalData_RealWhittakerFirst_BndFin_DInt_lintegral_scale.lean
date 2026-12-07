-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.DInt.lintegral_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:39:49.418298+00:00
-- url     : https://prove2.me/submissions/5331f835-d5d9-43d7-ac1c-a26690477326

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
theorem _root_.solution {f : ℝ → ENNReal} (hf : Measurable f) {N : ℝ} (hN : 0 < N) :
    ∫⁻ d, f (N⁻¹ * d) = ENNReal.ofReal N * ∫⁻ t, f t := by
  have hm : Measurable fun d : ℝ => N⁻¹ * d := by fun_prop
  have h := Real.map_volume_mul_left (a := N⁻¹) (inv_ne_zero hN.ne')
  rw [← lintegral_map hf hm, h, lintegral_smul_measure, inv_inv, abs_of_pos hN]
  rfl
end GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.DInt
