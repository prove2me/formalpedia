-- Prove2me | solution 1 for BN.schurComplementEntry_elimZ0_y_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:21:41.50868+00:00
-- url     : https://prove2.me/submissions/3d7d0c67-d46a-4156-8a5d-44c787b83d12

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
import Theorems.hex_da.hex_b5.Thm_BN_schurComplementEntry_eq_of_col
import Theorems.hex_05.hex_de.Thm_BN_MX_z0_z


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (j : Fin p) (i : Fin k) :
    schurComplementEntry (M (Xconfig s t ρ x)) (fun _ : Fin 1 ↦ idxZ0)
      (idxY j) (idxZ i) =
      M (Xconfig s t ρ x) (idxY j) (idxZ i) :=
  schurComplementEntry_eq_of_col _ _ fun _ ↦ MX_z0_z s t ρ x i
end BN
