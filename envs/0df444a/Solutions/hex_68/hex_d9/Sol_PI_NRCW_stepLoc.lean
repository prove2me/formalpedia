-- Prove2me | solution 1 for PI.NRCW.stepLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:07:15.980686+00:00
-- url     : https://prove2.me/submissions/9f758c00-c82b-4fc5-9460-c4ce2727a193

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_67.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemSpanO
import Definitions.hex_35.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXFinsetSum
import Theorems.hex_7d.hex_20.Thm_PI_NRCW_sgUp_eq_sum
import Theorems.hex_9e.hex_ec.Thm_PI_NRCW_loc_entry
import Theorems.hex_c8.hex_1c.Thm_PI_NRCW_intP_sum
import Theorems.hex_2e.hex_ca.Thm_PI_NRCW_valuation_le_one_of_isIntegralAt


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
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.NRCW
theorem _root_.solution (D : D7) : StepLoc D := by
  intro Λ T T' G G₁ G₂ n m hn hm hfr hC hC₁ hA1 hA2 _ hz₁ P hP
  have hg : ((gS D : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.mpr (by
    unfold gS; exact Nat.mul_ne_zero (D.host.g_prime 0).ne_zero (D.host.g_prime 1).ne_zero)
  rw [sgUp_eq_sum (fmat D G n), sgUp_eq_sum (fmat D G₁ m), ← Finset.sum_add_distrib, Finset.sum_div]
  exact valuation_le_one_of_isIntegralAt P (intP_sum P _ _ fun a _ =>
    loc_entry D Λ G G₁ G₂ n m hn hm hfr hC hC₁ hA1 hA2 hz₁ P hP hg a)
end PI.NRCW
