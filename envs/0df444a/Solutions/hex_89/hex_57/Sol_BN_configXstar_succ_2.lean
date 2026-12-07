-- Prove2me | solution 2 for BN.configXstar_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:03:24.195554+00:00
-- url     : https://prove2.me/submissions/a5b9b9a3-eccf-4b3a-9fb5-b06957b76e71

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
theorem solution {n : ℕ} (t : Fin (n + 1) → ℝ) :
    configXstar t = univ.sup' univ_nonempty t + 1 := by 
  rfl
