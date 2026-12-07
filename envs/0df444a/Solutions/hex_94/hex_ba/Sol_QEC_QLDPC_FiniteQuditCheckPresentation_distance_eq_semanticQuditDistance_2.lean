-- Prove2me | solution 2 for QEC.QLDPC.FiniteQuditCheckPresentation.distance_eq_semanticQuditDistance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:06.102596+00:00
-- url     : https://prove2.me/submissions/bc553508-811b-4dc7-964e-7b82940e2a62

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
