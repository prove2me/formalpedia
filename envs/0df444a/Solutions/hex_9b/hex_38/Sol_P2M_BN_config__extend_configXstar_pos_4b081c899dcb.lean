-- Prove2me | solution 1 for P2M_BN_config__extend_configXstar_pos_4b081c899dcb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:13:32.75113+00:00
-- url     : https://prove2.me/submissions/3d6947b2-809d-436d-8302-a8451e2dc7cd

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_ca.hex_30.Thm_BN_lt_configXstar
import Theorems.hex_04.hex_36.Thm_P2M_BN_config__extend_pos_7e22003393ac

set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution [NeZero k] (s t : Fin k → ℝ)
    {ρ : Fin p → ℝ} (hρ : ∀ j, 0 < ρ j) (x : Fin p → ℝ) (hs : ∀ i, 0 < s i)
    {ε : ℝ} (hε : 0 < ε) :
    0 < configγ s t (configExtendρ ρ ε) (configExtendx x (configXstar t)) :=
  configγ_extend_pos s t hρ x hs hε (lt_configXstar t)
end BN
