-- Prove2me | solution 1 for QEC.Distillation.Triorthogonal.BH12Protocol.decodedMarginalError_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Mrnaiq
-- created : 2026-11-11T19:49:42.29663+00:00
-- url     : https://prove2.me/submissions/04247054-a945-4ea7-8251-e72a2b0a1b8c

import Theorems.hex_90.hex_a0.Thm_QEC_Distillation_Triorthogonal_BH12Protocol_rawMarginalErrorWeight_nonneg
import Definitions.hex_fa.hex_b8.Def_QEC_Distillation_Triorthogonal_EvenFamily
import Definitions.hex_8e.hex_f8.Def_QEC_Distillation_Triorthogonal_NoisyInjection
import Definitions.hex_d9.hex_a5.Def_QEC_Coding_Stabilizer_JointMeasurement
import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_ed.hex_1e.Def_QEC_Distillation_Triorthogonal_Protocol
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.Triorthogonal
open QEC.Distillation.Triorthogonal.BH12Protocol
open Semantics
open Coding
open Coding.PauliSymplectic
open BH12EvenFamily
open BH12NoisyInjection
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe u

theorem solution (q : Nat) (p : ErrorParameter)
    (hpos : 0 < rawSuccessMass q p) (a : OddRow q) :
    0 ≤ decodedMarginalError q p hpos a := by
  simp only [decodedMarginalError, dif_pos hpos]
  exact div_nonneg (rawMarginalErrorWeight_nonneg q p a) hpos.le