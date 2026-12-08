-- Prove2me | solution 2 for QEC.Distillation.HH18Parameterized.resourceDecodedRun_operation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:24:31.394479+00:00
-- url     : https://prove2.me/submissions/fb802a28-efa1-4a75-b670-ee2e82b785c8

import Definitions.hex_bc.hex_1e.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_SuccessResidual
import Definitions.hex_88.hex_93.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_Decoder
import Definitions.hex_a7.hex_93.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_NormalizedRun
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.PauliSymplectic
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
attribute [local instance] QEC.Distillation.HH18Parameterized.instNormalizedRunClassicalDecidable
theorem solution {w r m : Nat}
    (h : Admissible w r m) (hdegree : 3 * r < m)
    (inputs : ResourceInput (physicalInputCount m w) QubitSpace) :
    (resourceDecodedRun h hdegree inputs).operation = decodedOperation h hdegree := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
