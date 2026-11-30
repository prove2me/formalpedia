-- Prove2me | solution 1 for Nikodym.MultiQuad.rank_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:16:04.069137+00:00
-- url     : https://prove2.me/submissions/364883b0-c399-4841-b4f0-7c706ee043aa

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold

set_option autoImplicit true
open Nikodym Nikodym.MultiQuad
noncomputable section
open Finset
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution : Fintype.card (Fin m → ℤˣ) = 2 ^ m := by
  rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin]
end Nikodym.MultiQuad
