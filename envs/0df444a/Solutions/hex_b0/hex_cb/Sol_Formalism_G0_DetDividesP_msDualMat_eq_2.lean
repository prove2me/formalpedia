-- Prove2me | solution 2 for Formalism.G0.DetDividesP.msDualMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:32.77776+00:00
-- url     : https://prove2.me/submissions/20596645-c652-4d8c-a596-7dc3e27ace74

import Definitions.hex_f5.hex_e3.Def_Formalism_SubspaceCounting_StatementW
import Definitions.hex_7f.hex_20.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_DetDivides
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Polynomial
open Formalism Formalism.G0 Formalism.G0.DetDividesP
open Formalism.G0
variable {L : Type} [Field L] {r : ℕ}
theorem solution (g : GL (Fin r) L) : msDualMat g = (nMat g).transpose := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
