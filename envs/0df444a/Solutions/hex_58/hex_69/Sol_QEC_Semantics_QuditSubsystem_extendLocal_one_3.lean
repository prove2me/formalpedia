-- Prove2me | solution 3 for QEC.Semantics.QuditSubsystem.extendLocal_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:20:40.494643+00:00
-- url     : https://prove2.me/submissions/ad3bd360-374d-444f-8e26-f6c7ad700507

import Definitions.hex_13.hex_64.Def_QEC_Semantics_ErrorCorrection_QuditReplacement
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_0c.hex_6e.Def_QEC_Semantics_ErrorCorrection_Detectability
import Definitions.hex_8f.hex_5b.Def_QEC_Semantics_ErrorCorrection_QuditNoInformation
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Semantics.QuditSubsystem
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {q : ι → Nat}
theorem solution (S : QuditSubsystem q) :
    S.extendLocal (1 : Operator S.selectedSystem) = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Operator; try unfold S.selectedSystem; first | rfl | simp_all | ring | omega | grind | aesop)
