-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.Avg.isUnit_det_of_cartan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:23:03.438646+00:00
-- url     : https://prove2.me/submissions/d8918070-bf36-4817-9d97-760d4cc1b7a8

import Definitions.hex_88.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfA
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
import Definitions.hex_dd.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasFDerivAtIntegralPIter
import Definitions.hex_f2.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsUnitDetOfCartan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf Formalism.IndefR.Tow.SobPf.Avg
variable {n : ℕ}
namespace Formalism.IndefR.Tow.SobPf.Avg
theorem _root_.solution {G s : Matrix (Fin n) (Fin n) ℂ} (hs : IsCartanInv G s) : IsUnit G.det := by
  unfold Formalism.IndefR.Datum.IsCartanInv at hs
  obtain ⟨_, _, hp⟩ := hs
  have h : (G * s).det ≠ 0 := hp.det_pos.ne'
  rw [Matrix.det_mul] at h
  exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul h)
end Formalism.IndefR.Tow.SobPf.Avg
