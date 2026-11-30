-- Prove2me | solution 1 for QEC.Distillation.BK15.NoisyInput.hInputSquaredOverlap_eq_hInputFidelity_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T00:59:05.901736+00:00
-- url     : https://prove2.me/submissions/a3d93dc9-c73b-43b5-8689-40918f1e7707

import Definitions.hex_dd.hex_cf.Def_QEC_Coding_Stabilizer_Measurement
import Definitions.hex_21.hex_6d.Def_QEC_Distillation_FifteenQubitH_Code
import Definitions.hex_19.hex_53.Def_QEC_Distillation_Universality_HResourcePhase
import Definitions.hex_5a.hex_13.Def_QEC_Distillation_Core_MagicStateProtocol
import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_6d.hex_9f.Def_QEC_Distillation_FifteenQubitH_NoisyInput
import Theorems.hex_f7.hex_08.Thm_QEC_Distillation_OneQubitMagic_hProjector_isSymmetricProjection
import Theorems.hex_88.hex_1e.Thm_QEC_Distillation_OneQubitMagic_projectionSquaredOverlap_nonneg


set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK15
open QEC.Distillation.BK15.NoisyInput
open Semantics Semantics.Qubit
open OneQubitMagic
open Coding.PauliSymplectic
open scoped BigOperators TensorProduct
universe u v w
attribute [local instance 100] Fintype.ofFinite
namespace QEC.Distillation.BK15.NoisyInput
theorem _root_.solution
    (rho : DensityOperator QubitSpace) :
    hInputSquaredOverlap rho = hInputFidelity rho ^ 2 := by
  unfold hInputSquaredOverlap hInputFidelity hDirectionFidelity projectionFidelity
  rw [Real.sq_sqrt]
  exact projectionSquaredOverlap_nonneg (hProjector hReference) rho
    (hProjector_isSymmetricProjection hReference)
end QEC.Distillation.BK15.NoisyInput
