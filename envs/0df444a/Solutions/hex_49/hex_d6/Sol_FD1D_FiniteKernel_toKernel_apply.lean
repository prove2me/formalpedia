-- Prove2me | solution 1 for FD1D.FiniteKernel.toKernel_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:32:37.945857+00:00
-- url     : https://prove2.me/submissions/69b353fc-795c-4cc2-bca2-508925843796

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
open FD1D.FiniteKernel
variable {α : Type*} [Fintype α]
namespace FD1D.FiniteKernel
theorem _root_.solution [MeasurableSpace α] [MeasurableSingletonClass α]
    (K : FiniteKernel α) (x : α) :
    K.toKernel x = (K.rowLaw x).toMeasure :=
  rfl
end FD1D.FiniteKernel
