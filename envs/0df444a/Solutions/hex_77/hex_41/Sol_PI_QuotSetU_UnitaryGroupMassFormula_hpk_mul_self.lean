-- Prove2me | solution 1 for PI.QuotSetU.UnitaryGroupMassFormula.hpk_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:41:23.329937+00:00
-- url     : https://prove2.me/submissions/808e341c-8135-4b18-a0ac-ea83456275e7

import Definitions.hex_51.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_SsetGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Theorems.hex_24.hex_b4.Thm_PI_QuotSetU_UnitaryGroupMassFormula_hpk_eq
import Theorems.hex_7a.hex_65.Thm_P2M_PI_QuotSetU_UnitaryGroupMassFormula_h__h__cabeda697d55
import Theorems.hex_58.hex_52.Thm_PI_QuotSetU_UnitaryGroupMassFormula_hs_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula
open PI PI.QuotSetU
namespace PI.QuotSetU.UnitaryGroupMassFormula
theorem _root_.solution (k r : ℕ) : Hpk k r * Hpk k r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (hσ k r i)]
  · rw [hpk_eq, hpk_eq, if_pos rfl, hσ_hσ, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl]
      exact hs_mul k r _
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  · intro l _ hl
    rw [hpk_eq, if_neg hl, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
end PI.QuotSetU.UnitaryGroupMassFormula
