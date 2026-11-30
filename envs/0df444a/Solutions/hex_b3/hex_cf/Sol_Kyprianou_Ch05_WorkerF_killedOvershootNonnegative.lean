-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.killedOvershootNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:33:32.295436+00:00
-- url     : https://prove2.me/submissions/3e8e45cd-b1ca-4c45-8021-36b91401b26c

import Mathlib
import Theorems.hex_ea.hex_38.Thm_Kyprianou_Ch05_monotonePassageClockNonnegativeV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Theorems.hex_63.hex_87.Thm_Kyprianou_Ch05_passageStrictClockAfterV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false


theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal) (eta x : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta) (hx : 0 ≤ x) :
    ∀ᵐ w ∂P, PassageFinite Y death x w → 0 ≤ passageOvershoot Y death x w := by
  classical
  obtain ⟨T,hTm,hT⟩ := monotonePassageClockNonnegativeV1 x hx
  filter_upwards [hKilled.1.2,hKilled.1.1.cadlag_ae] with w hm hc
  intro hfin
  let f : NNReal → ℝ := fun s => Y s w
  have hTu := hT f hm (congrFun hKilled.1.1.start_zero w)
  have hk := strictKilledClockFromUnkilledV1 Y death x w (T f) hTu
  have hlt : T f < (death w : ENNReal) := by
    by_contra h
    apply hfin
    change strictUpcrossing Y death x w = (⊤ : WithTop NNReal)
    have he : (strictUpcrossing Y death x w : ENNReal) = (⊤ : ENNReal) := hk.trans (if_neg h)
    exact he
  have hne : T f ≠ ⊤ := ne_of_lt (hlt.trans_le le_top)
  let t := (T f).toNNReal
  have ht : (t : ENNReal) = T f := ENNReal.coe_toNNReal hne
  have hclock : (sInf ((fun s : NNReal => (s : WithTop NNReal)) ''
      {s : NNReal | 0 < s ∧ x < f s})) = (t : WithTop NNReal) := by
    change (sInf ((fun s : NNReal => (s : ENNReal)) ''
      {s : NNReal | 0 < s ∧ x < f s})) = (t : ENNReal)
    rw [← hTu, ht]
  have hlim : Tendsto f (nhdsWithin t (Ioi t)) (nhds (f t)) :=
    (hc t).1.mono Ioi_subset_Ici_self
  have hge : x ≤ f t := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (passageStrictClockAfterV1 f hm x s (by
      rw [hclock]
      exact WithTop.coe_lt_coe.mpr hs)).le
  have he : passageFiniteTime Y death x w = t := by
    have heq : (strictUpcrossing Y death x w : ENNReal) = T f := hk.trans (if_pos hlt)
    exact congrArg ENNReal.toNNReal heq
  change 0 ≤ Y (passageFiniteTime Y death x w) w - x
  rw [he]
  exact sub_nonneg.mpr hge
