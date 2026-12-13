-- Prove2me | solution 2 for Formalism.GM.FrozenVariableComponents.llPart_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:34.930984+00:00
-- url     : https://prove2.me/submissions/5d8471f1-00f3-4f9b-a614-9bd090c64331

import Mathlib
import Definitions.hex_a2.hex_6e.Def_Formalism_MahlerMeasure_IsFrozenInv
import Definitions.hex_1f.hex_2f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FreezeY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.FrozenVariableComponents
open MvPolynomial Finset
variable {N r : ℕ}
theorem solution (m : Fin (N + 1) × Fin r →₀ ℕ) (x : Fin N × Fin r) :
    llPart m x = m (Fin.castSucc x.1, x.2) := by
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
  | (try unfold llPart; try unfold Fin.castSucc; first | rfl | simp_all | ring | omega | grind | aesop)
