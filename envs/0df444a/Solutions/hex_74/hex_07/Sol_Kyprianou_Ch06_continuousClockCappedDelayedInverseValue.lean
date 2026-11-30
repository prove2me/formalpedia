-- Prove2me | solution 1 for Kyprianou.Ch06.continuousClockCappedDelayedInverseValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:52:43.355916+00:00
-- url     : https://prove2.me/submissions/a0dae837-1a0a-495e-b0af-8b6d80ccd821

import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Capping the next contact and the delayed observation yields the same clock value. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal) (w : Omega)
    (hm : Monotone (fun t => L t w))
    (hc : Continuous (fun t => L t w)) (hz : L 0 w = 0)
    (a b : NNReal) :
    L ((min (inverseLocalTime L (L a w) w) (b : WithTop NNReal)).untopD b) w =
      L (min a b) w := by
  let T := inverseLocalTime L (L a w) w
  have ha : (a : WithTop NNReal) ≤ T := by
    unfold T inverseLocalTime
    apply le_sInf
    rintro _ ⟨u,hu,rfl⟩
    exact WithTop.coe_le_coe.mpr (le_of_not_gt fun h => (not_lt_of_ge (hm h.le)) hu)
  by_cases hab : b ≤ a
  · rw [min_eq_right (WithTop.coe_le_coe.mpr hab |>.trans ha),
      WithTop.untopD_coe,min_eq_right hab]
  · have hab' : a ≤ b := le_of_not_ge hab
    rw [min_eq_left hab']
    by_cases hTb : T ≤ (b : WithTop NNReal)
    · rw [show inverseLocalTime L (L a w) w = T from rfl,min_eq_left hTb]
      have hfin : T ≠ ⊤ := ne_of_lt (hTb.trans_lt (WithTop.coe_lt_top b))
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
      rw [← hu,WithTop.untopD_coe]
      exact (WorkerC.continuousInverseRestart L w hm hc hz (L a w) u hu.symm).1
    · have hbT : (b : WithTop NNReal) < T := lt_of_not_ge hTb
      rw [show inverseLocalTime L (L a w) w = T from rfl,min_eq_right hbT.le,
        WithTop.untopD_coe]
      apply le_antisymm _ (hm hab')
      by_contra! h
      have hle : T ≤ (b : WithTop NNReal) := by
        unfold T inverseLocalTime
        exact sInf_le ⟨b,h,rfl⟩
      exact (not_le_of_gt hbT) hle
