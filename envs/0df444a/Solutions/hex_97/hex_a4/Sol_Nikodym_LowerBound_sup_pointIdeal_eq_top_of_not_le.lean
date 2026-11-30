-- Prove2me | solution 1 for Nikodym.LowerBound.sup_pointIdeal_eq_top_of_not_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:25:05.366075+00:00
-- url     : https://prove2.me/submissions/e3c60815-f74f-49ca-9798-89bdb9a51c7f

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_41.hex_41.Thm_Nikodym_LowerBound_pointIdeal_isMaximal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} {x : Fin d → K}
    (h : ¬ I ≤ pointIdeal x) : I ⊔ pointIdeal x = ⊤ := by
  by_contra hne
  have heq : pointIdeal x = I ⊔ pointIdeal x :=
    (pointIdeal_isMaximal x).eq_of_le hne le_sup_right
  exact h (heq ▸ le_sup_left)
end Nikodym.LowerBound
