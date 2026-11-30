-- Prove2me | solution 1 for BN.MX_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:30:12.341065+00:00
-- url     : https://prove2.me/submissions/85c005bd-c627-4594-9a72-26ac53f8214d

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
import Theorems.hex_91.hex_fa.Thm_BN_IsCompletelyPositive_isHermitian
import Theorems.hex_80.hex_6b.Thm_BN_M_posSemidef
import Theorems.hex_c1.hex_04.Thm_BN_Xconfig_posSemidef


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    (M (Xconfig s t ρ x)).IsHermitian :=
  (M_posSemidef (Xconfig_posSemidef s t ρ x)).isHermitian
end BN
