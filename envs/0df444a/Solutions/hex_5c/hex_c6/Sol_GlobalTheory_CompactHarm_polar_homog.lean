-- Prove2me | solution 1 for GlobalTheory.CompactHarm.polar_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:40:55.267509+00:00
-- url     : https://prove2.me/submissions/084cd525-d389-4a11-a885-bbf309fa5d85

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution (u v : σ) {d : ℕ} {P : MvPolynomial σ ℂ} (h : P.IsHomogeneous d) :
    (polar ℂ u v P).IsHomogeneous d := by
  rw [polar_apply]
  rcases d with _ | d
  · have := h.totalDegree_le
    rw [Nat.le_zero, totalDegree_eq_zero_iff_eq_C] at this
    rw [this, pderiv_C, mul_zero]
    exact isHomogeneous_zero _ _ _
  · have := (isHomogeneous_X ℂ u).mul (h.pderiv (i := v))
    rwa [Nat.add_sub_cancel, add_comm] at this
end GlobalTheory.CompactHarm
