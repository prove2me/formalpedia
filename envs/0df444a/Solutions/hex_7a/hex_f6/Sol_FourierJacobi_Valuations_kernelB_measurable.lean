-- Prove2me | solution 1 for FourierJacobi.Valuations.kernelB_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:43:17.062154+00:00
-- url     : https://prove2.me/submissions/62c6a075-9074-496d-a2bf-3ce9dcb00b64

import Definitions.hex_91.hex_38.Def_FourierJacobi_Valuations_LocalMatrix
import Definitions.hex_83.hex_44.Def_FourierJacobi_Measure_IntegerShells
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Definitions.hex_47.hex_dc.Def_FourierJacobi_Valuations_KernelIndices
import Theorems.hex_a8.hex_1f.Thm_FourierJacobi_Valuations_kernelEntryIndex_measurable
import Theorems.hex_1c.hex_8b.Thm_FourierJacobi_Valuations_kernelMinorIndex_measurable

set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Valuations
open FourierJacobi.LocalMatrix
variable {K : Type*} [Field K]
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
attribute [local instance] FourierJacobi.Valuations.kernelField_t2Space
attribute [local instance] FourierJacobi.Valuations.kernelField_secondCountable
namespace FourierJacobi.Valuations
theorem _root_.solution : Measurable (kernelB K) :=
  (kernelMinorIndex_measurable K).sub ((kernelEntryIndex_measurable K).const_mul 2)
end FourierJacobi.Valuations
