-- Prove2me | solution 2 for QEC.Distillation.Triorthogonal.BH12Protocol.logicalABasisNegativeWeight_logicalErrorDensity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T21:49:24.383224+00:00
-- url     : https://prove2.me/submissions/80a290ff-801e-4cd6-88e7-1f8ff15f0768

import Definitions.hex_fa.hex_b8.Def_QEC_Distillation_Triorthogonal_EvenFamily
import Definitions.hex_8e.hex_f8.Def_QEC_Distillation_Triorthogonal_NoisyInjection
import Definitions.hex_d9.hex_a5.Def_QEC_Coding_Stabilizer_JointMeasurement
import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_ed.hex_1e.Def_QEC_Distillation_Triorthogonal_Protocol
import Theorems.hex_35.hex_7d.Thm_QEC_Distillation_Triorthogonal_BH12Protocol_logicalABasisInstrument_branch_negative_logicalErrorDensity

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
namespace QEC.Distillation.Triorthogonal.BH12Protocol
theorem _root_.solution {q : Nat}
    (a : OddRow q) (logical : Word (ZMod 2) (OddRow q)) :
    logicalABasisNegativeWeight a (logicalErrorDensity logical) =
      if logical a = 0 then 0 else 1 := by
  rw [logicalABasisNegativeWeight, FiniteInstrument.bornWeight,
    logicalABasisInstrument_branch_negative_logicalErrorDensity]
  by_cases hbit : logical a = 0
  · rw [if_pos hbit, if_pos hbit]
    norm_num
  · rw [if_neg hbit, if_neg hbit,
      (logicalErrorDensity logical).trace_one]
    norm_num
end QEC.Distillation.Triorthogonal.BH12Protocol
