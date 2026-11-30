-- Prove2me | solution 1 for BN.configIdxEmbed_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:49:05.617143+00:00
-- url     : https://prove2.me/submissions/a985da4a-2058-4c93-854c-8484bc8a1da3

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_bd.hex_4e.Thm_BN_configIdxEmbed_val

set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution {α β : ConfigIdx k p} :
    configIdxEmbed α < configIdxEmbed β ↔ α < β := by
  rw [Fin.lt_def, Fin.lt_def, configIdxEmbed_val, configIdxEmbed_val]
end BN
