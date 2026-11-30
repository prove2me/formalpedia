-- Prove2me | solution 1 for QEC.Distillation.HH18Parameterized.decodedRetryPoolPhysicalProtocolCoordinateRawError_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T21:02:14.147704+00:00
-- url     : https://prove2.me/submissions/a35bd933-5531-4da8-b9bf-9a7c56c1a041

import Definitions.hex_51.hex_84.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Physical_Run
import Definitions.hex_04.hex_d9.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Physical_Accounting
import Definitions.hex_90.hex_0e.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Records_AcceptedPortRecordProduct
import Definitions.hex_75.hex_8e.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Physical_OutputCoordinate
import Theorems.hex_60.hex_51.Thm_QEC_Semantics_FiniteInstrument_bornWeight_nonneg


set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open Semantics.FiniteInstrument
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12NoisyInjection.OneQubit
attribute [local instance 100] Fintype.ofFinite
namespace QEC.Distillation.HH18Parameterized
theorem _root_.solution
    (m w z q : Nat) (hz : 0 < z)
    (coordinate :
      decodedRetryPoolPhysicalProtocolOutputCoordinate m w z q hz)
    (rho : DensityOperator
      (decodedRetryPoolPhysicalProtocolOutputCarrier m w z q hz)) :
    0 <= decodedRetryPoolPhysicalProtocolCoordinateRawError
      m w z q hz coordinate rho :=
  aBasisInstrument.bornWeight_nonneg .negative _
end QEC.Distillation.HH18Parameterized
