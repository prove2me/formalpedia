-- Prove2me | solution 2 for Nikodym.MultiQuad.rank_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:10.331513+00:00
-- url     : https://prove2.me/submissions/2a9b2e22-3739-4bfc-bbde-f0655578b153

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold
set_option autoImplicit true
open Nikodym Nikodym.MultiQuad
noncomputable section
open Finset
variable {m : ℕ} {r : Fin m → ℕ}
theorem solution : Fintype.card (Fin m → ℤˣ) = 2 ^ m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
