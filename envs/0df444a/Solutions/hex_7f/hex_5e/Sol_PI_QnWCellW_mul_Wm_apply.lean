-- Prove2me | solution 1 for PI.QnWCellW.mul_Wm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:33.535284+00:00
-- url     : https://prove2.me/submissions/77ee7f55-f202-41e7-b206-3382b629560c

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_da.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylCellRange_ReflectionMultiplicationOnBigCell
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_21.hex_3a.Thm_PI_QnWCellW_swp_swp
import Theorems.hex_52.hex_6e.Thm_PI_QnWCellW_Wm_range_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val

set_option autoImplicit false
open Matrix Finset
open PI PI.QnWCellW
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
namespace PI.QnWCellW
theorem _root_.solution (k r : ℕ) (c : Fin r → ℂ) (M : Mx k r) (p q : Fin (2 * r + k + 1)) :
    (M * Wm k r (Finset.range r) c) p q = M p (swp k r q) * cf k r c (swp k r q) := by
  rw [Matrix.mul_apply]
  have e : ∀ x, Wm k r (Finset.range r) c x q = if x = swp k r q then cf k r c x else 0 := by
    intro x
    rw [Wm_range_apply]
    by_cases h : x = swp k r q
    · subst h
      simp [swp_swp]
    · rw [if_neg h, if_neg]
      intro h'
      apply h
      rw [h', swp_swp]
  simp_rw [e]
  simp [mul_ite]
end PI.QnWCellW
