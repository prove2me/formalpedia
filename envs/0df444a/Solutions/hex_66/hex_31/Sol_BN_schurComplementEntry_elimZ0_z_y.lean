-- Prove2me | solution 1 for BN.schurComplementEntry_elimZ0_z_y
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:20:59.004361+00:00
-- url     : https://prove2.me/submissions/11dfd344-7321-4535-918f-9b19cf6392bf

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
import Theorems.hex_b5.hex_ba.Thm_BN_schurComplementEntry_eq_of_row
import Theorems.hex_82.hex_1e.Thm_BN_MX_z_z0

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (i : Fin k) (j : Fin p) :
    schurComplementEntry (M (Xconfig s t ρ x)) (fun _ : Fin 1 ↦ idxZ0)
      (idxZ i) (idxY j) =
      M (Xconfig s t ρ x) (idxZ i) (idxY j) :=
  schurComplementEntry_eq_of_row _ _ fun _ ↦ MX_z_z0 s t ρ x i
end BN
