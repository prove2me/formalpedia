-- Prove2me | solution 2 for BN.elimColE_embed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:32:42.06481+00:00
-- url     : https://prove2.me/submissions/ad328c91-9829-48a1-950b-3c220b4313d7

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
set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
theorem solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (a : Option (Fin k)) :
    elimColE s t ρ x (elimEEmbed a) = fun b => elimEE s t ρ x a b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
