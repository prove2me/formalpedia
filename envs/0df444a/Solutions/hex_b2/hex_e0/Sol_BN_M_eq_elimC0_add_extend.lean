-- Prove2me | solution 1 for BN.M_eq_elimC0_add_extend
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:44:44.465825+00:00
-- url     : https://prove2.me/submissions/33c72f88-00be-4556-9564-a877a33d87d4

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_99.hex_fa.Thm_BN_elimC0_eq_elimGramE
import Theorems.hex_69.hex_0a.Thm_BN_M_eq_elimGramE_add_extend

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) :
    M (Xconfig s t ρ x) =
      elimC0 s t ρ x + extendByZeroT (k := k) (elimSchurR s t ρ x) := by
  rw [elimC0_eq_elimGramE s t ρ x hs ht hρ hx,
    M_eq_elimGramE_add_extend s t ρ x hs ht hρ hx]
end BN
