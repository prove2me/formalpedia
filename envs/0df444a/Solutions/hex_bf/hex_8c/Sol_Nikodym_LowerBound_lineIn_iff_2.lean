-- Prove2me | solution 2 for Nikodym.LowerBound.lineIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:14:27.573934+00:00
-- url     : https://prove2.me/submissions/9259b07d-2d91-4157-b765-b58a97d7cbdb

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {b v : Fin d → K}
theorem solution : LineIn I b v ↔ ∀ f ∈ I, lineRes b v f = 0 := by 
  first | exact Iff.rfl | rfl | simp | tauto
