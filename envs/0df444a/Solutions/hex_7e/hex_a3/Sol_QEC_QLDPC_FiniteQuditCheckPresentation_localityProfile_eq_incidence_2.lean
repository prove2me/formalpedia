-- Prove2me | solution 2 for QEC.QLDPC.FiniteQuditCheckPresentation.localityProfile_eq_incidence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:15:03.592148+00:00
-- url     : https://prove2.me/submissions/db421395-d708-4ac4-9186-efffbcb9aa2a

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
    P.localityProfile = P.incidence.localityProfile := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
