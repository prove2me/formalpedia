-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.fact2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:37:49.826837+00:00
-- url     : https://prove2.me/submissions/78ce5725-94a1-4c14-8c9d-2f78132344b9

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
variable (m : ℕ)
attribute [local simp] QuadraticAlgebra.re_one QuadraticAlgebra.im_one
namespace PositivityTheory.HtPt.Kftwo
theorem _root_.solution (hp : (4 * m - 1).Prime) (r : Q1 m) : r ^ 2 ≠ -1 + 0 * r := fun h => by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp [Nat.not_prime_zero] at hp
    · exact h
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  simp [pow_two] at h1 h2
  have hb : r.im ≠ 0 := fun h0 => by
    rw [h0] at h1
    nlinarith [sq_nonneg r.re]
  have ha : r.im = -2 * r.re := by
    have : r.im * (r.im + 2 * r.re) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hb
    · linear_combination h
  have hr : r.re ≠ 0 := fun h0 => hb (by rw [ha, h0, mul_zero])
  have hd : ((4 * m - 1 : ℕ) : ℚ) = (1 / r.re) * (1 / r.re) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    rw [ha] at h1
    linear_combination -h1
  have hs : IsSquare ((4 * m - 1 : ℕ) : ℚ) := ⟨_, hd⟩
  exact hp.not_isSquare (Rat.isSquare_natCast_iff.1 hs)
end PositivityTheory.HtPt.Kftwo
