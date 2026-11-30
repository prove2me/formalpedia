-- Prove2me | solution 1 for PI.SzEatI.W.Sc_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:26:43.394389+00:00
-- url     : https://prove2.me/submissions/75855c49-1d1f-4191-85cb-e680f91b52e0

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7} (L : SizeData₂ D)
namespace PI.SzEatI.W
theorem _root_.solution (hSz : Formalism.MainNotions.SizesAt L) (hbb : L.sc.b' ≤ L.sc.b) : L.Sc ≤ L.sc.b := by
  have h := hSz
  unfold Formalism.MainNotions.SizesAt at h
  have hD := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold Formalism.MainNotions.SizeDel at hD
  have h4 : (D.R.k : ℝ) * L.Sc ≤ L.sc.w'' D.R.n := hD.2.2.2.1
  have hk : (1 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    exact Nat.one_le_cast.mpr (by omega)
  have hn : (1 : ℝ) ≤ D.R.n := by
    have h3 := D.R.m_le_f
    have h5 := D.R.two_le_m
    have : 1 ≤ D.R.n := by
      unfold Formalism.BasicNotions.Ranks.n
      omega
    exact Nat.one_le_cast.mpr this
  have hx : 1 < L.sc.x := L.sc.one_lt_alt
  have hSc : 0 < L.Sc := L.Sc_pos
  have hw : L.sc.w'' D.R.n = L.sc.b' / (L.sc.x * D.R.n) := rfl
  have hkS : L.Sc ≤ D.R.k * L.Sc := by nlinarith
  have hxn : 0 < L.sc.x * D.R.n := mul_pos (by linarith) (by linarith)
  have hw0 : 0 < L.sc.w'' D.R.n := by linarith
  have hb'0 : 0 < L.sc.b' := by
    rw [hw] at hw0
    exact (div_pos_iff_of_pos_right hxn).mp hw0
  have hw' : L.sc.w'' D.R.n ≤ L.sc.b' := by
    rw [hw]
    exact div_le_self hb'0.le (one_le_mul_of_one_le_of_one_le hx.le hn)
  linarith
end PI.SzEatI.W
