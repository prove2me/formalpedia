-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.measurable_gW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:28:47.906511+00:00
-- url     : https://prove2.me/submissions/53f6028f-f1ee-4811-ae8d-8b3cc2787375

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
import Definitions.hex_f2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDet
import Theorems.hex_b6.hex_2e.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_BndFin_measurable_det
import Theorems.hex_f7.hex_3d.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_BndFin_measurable_nrm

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
theorem _root_.solution (J : ℕ) (c : ℝ) : Measurable (gW J c) := by
  have h3 := measurable_det
  have h4 := measurable_nrm
  unfold gW
  fun_prop
end GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin
