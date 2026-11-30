-- Prove2me | solution 1 for FD1D.FiniteLaw.integrable_toMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:40:14.142517+00:00
-- url     : https://prove2.me/submissions/799d5b5c-0514-4bf5-b4c0-eb58df2affd4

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
    [MeasurableSingletonClass α] (μ : FiniteLaw α) (f : α → ℝ) :
    Integrable f μ.toMeasure :=
  Integrable.of_finite
end FD1D.FiniteLaw
