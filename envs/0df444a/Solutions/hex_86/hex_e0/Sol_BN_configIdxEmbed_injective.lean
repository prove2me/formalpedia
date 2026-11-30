-- Prove2me | solution 1 for BN.configIdxEmbed_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:49:27.603747+00:00
-- url     : https://prove2.me/submissions/b960f5a5-0548-4683-898e-07a7e965cdb4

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
theorem _root_.solution :
    Injective (configIdxEmbed (k := k) (p := p)) := by
  intro α β h
  exact Fin.eq_of_val_eq ((configIdxEmbed_val α).symm.trans
    ((congrArg Fin.val h).trans (configIdxEmbed_val β)))
end BN
