-- Prove2me | solution 3 for Formalism.G0.DetDividesP.msDualMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:08.63883+00:00
-- url     : https://prove2.me/submissions/ea4e0f16-0224-49b4-bc16-f471c7ec8755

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold msDualMat; try unfold nMat; try unfold transpose; first | rfl | omega | ring | norm_num | simp_all | grind)
