-- Prove2me | solution 3 for Nikodym.LowerBound.lineIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:04.479714+00:00
-- url     : https://prove2.me/submissions/4a0bc4b9-7a93-4801-94fd-3247264672af

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {b v : Fin d → K}
theorem solution : LineIn I b v ↔ ∀ f ∈ I, lineRes b v f = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold LineIn; try unfold lineRes; first | tauto | simp_all | grind | aesop)
