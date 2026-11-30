-- Prove2me | solution 1 for PI.ScalarPairDr.W.exists_ne_zero_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:20:20.340134+00:00
-- url     : https://prove2.me/submissions/ccb27565-e76f-4b86-81a0-f277a2ecc5d4

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_MemThPairs
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Theorems.hex_f9.hex_e7.Thm_PI_ScalarPairDr_W_ddS_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.ScalarPairDr PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.ScalarPairDr.W
theorem _root_.solution (D : D7) (j : ℤ) :
    ∃ x : D.host.E, x ≠ 0 ∧ x ∈ (ddS D ^ j : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by
  have h : ddS D ^ j ≠ 0 := zpow_ne_zero j (ddS_ne_zero D)
  by_contra hne
  push_neg at hne
  apply h
  rw [FractionalIdeal.eq_zero_iff]
  intro x hx
  by_contra hx0
  exact hne x hx0 hx
end PI.ScalarPairDr.W
