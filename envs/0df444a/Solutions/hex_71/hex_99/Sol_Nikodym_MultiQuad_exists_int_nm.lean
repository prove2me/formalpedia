-- Prove2me | solution 1 for Nikodym.MultiQuad.exists_int_nm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:04:34.023819+00:00
-- url     : https://prove2.me/submissions/aeedb81c-d8a4-4c60-94c9-e51f40abb0b0

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Theorems.hex_e5.hex_08.Thm_Nikodym_MultiQuad_nm_eq_normInt

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    ∃ N : ℤ, nm r x = (N : Order r) :=
  ⟨normInt hr1 hsq hcop x, nm_eq_normInt hr1 hsq hcop x⟩
end Nikodym.MultiQuad
