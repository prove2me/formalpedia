-- Prove2me | solution 1 for BN.configXstar_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:34:11.013725+00:00
-- url     : https://prove2.me/submissions/a871897f-bbaf-4a0d-a412-6721ff7fe49a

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
namespace BN
theorem _root_.solution {n : ℕ} (t : Fin (n + 1) → ℝ) :
    configXstar t = univ.sup' univ_nonempty t + 1 := rfl
end BN
