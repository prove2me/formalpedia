-- Prove2me | solution 1 for BN.euclid_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:01:23.837788+00:00
-- url     : https://prove2.me/submissions/efae6b78-7700-4de7-8105-7e4714bdb625

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_8f.hex_78.Thm_BN_euclid_inner_nonneg

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (w : Fin 2 → ℝ) : euclid w = 0 ↔ w = 0 := by
  rw [euclid, Real.sqrt_eq_zero (euclid_inner_nonneg _), dotProduct_self_eq_zero]
end BN
