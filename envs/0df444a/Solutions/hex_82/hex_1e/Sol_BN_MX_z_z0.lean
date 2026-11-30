-- Prove2me | solution 1 for BN.MX_z_z0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:02:53.500981+00:00
-- url     : https://prove2.me/submissions/c8f70c28-643e-4f45-9b60-9ee9185eba7e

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
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply
import Theorems.hex_5b.hex_7c.Thm_BN_M_apply_of_ne
import Theorems.hex_ab.hex_83.Thm_BN_Xconfig_isSymm
import Theorems.hex_bb.hex_70.Thm_BN_Xconfig_z0_z
import Theorems.hex_ca.hex_1b.Thm_BN_idxZ0_ne_idxZ
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i : Fin k) :
    M (Xconfig s t ρ x) (idxZ i) idxZ0 = 0 := by
  rw [M_apply_of_ne _ (Xconfig_isSymm s t ρ x) (idxZ0_ne_idxZ (p := p) i).symm]
  rw [posPart_apply, (Xconfig_isSymm s t ρ x).apply, Xconfig_z0_z,
    max_eq_right (neg_nonpos.mpr (Real.sqrt_nonneg _)), zero_pow (by decide)]
end BN
