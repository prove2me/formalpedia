-- Prove2me | solution 3 for QEC.QLDPC.FiniteQuditCheckPresentation.distance_eq_semanticQuditDistance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:50.688318+00:00
-- url     : https://prove2.me/submissions/c362891d-ec9d-4164-836a-4fea750985af

import Definitions.hex_ce.hex_31.Def_QEC_Coding_QLDPC_Core
import Definitions.hex_0c.hex_6e.Def_QEC_Semantics_ErrorCorrection_Detectability
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_2f.hex_cc.Def_QEC_Coding_QLDPC_FiniteQuditCheckPresentation
set_option autoImplicit false
noncomputable section
open QEC
open QEC.QLDPC
universe u v
open QEC.QLDPC.FiniteQuditCheckPresentation
variable {ι : Type u} {κ : Type v}
variable [Fintype ι] [DecidableEq ι] [Fintype κ]
theorem solution
    (P : FiniteQuditCheckPresentation ι κ) :
    P.distance = semanticQuditDistance
      (uniformQuditDimensions (ι := ι) P.alphabetSize) P.code := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold P.alphabetSize; try unfold P.code; first | rfl | ring | abel | norm_num | simp_all | grind)
