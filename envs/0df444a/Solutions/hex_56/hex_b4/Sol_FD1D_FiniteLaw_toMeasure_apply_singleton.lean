-- Prove2me | solution 1 for FD1D.FiniteLaw.toMeasure_apply_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:31:36.464175+00:00
-- url     : https://prove2.me/submissions/5accd5c5-bcd4-43d1-958c-bdd0ba18a27d

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge

set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal
open FD1D.FiniteLaw
variable {α β Ω : Type*} [Fintype α]
namespace FD1D.FiniteLaw
theorem _root_.solution [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : FiniteLaw α) (x : α) :
    μ.toMeasure ({x} : Set α) = ENNReal.ofReal (μ.mass x) := by
  rw [toMeasure,
    PMF.toMeasure_apply_singleton μ.toPMF x (MeasurableSet.singleton x)]
  rfl
end FD1D.FiniteLaw
