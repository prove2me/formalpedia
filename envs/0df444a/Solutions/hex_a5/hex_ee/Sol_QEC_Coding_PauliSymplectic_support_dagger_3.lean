-- Prove2me | solution 3 for QEC.Coding.PauliSymplectic.support_dagger
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:47.736677+00:00
-- url     : https://prove2.me/submissions/65dd6a7c-f4ef-4219-964d-a49b5008a6c0

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open Classical
open scoped BigOperators
universe u w
open QEC.Coding.PauliSymplectic
variable {ι : Type u} [Fintype ι]
variable [DecidableEq ι]
theorem solution (P : Binary ι) :
    support (binaryDagger P) = support P := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
