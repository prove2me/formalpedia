-- Prove2me | solution 1 for Kyprianou.Ch05.strictPassageLowerBarrierSameTimeAEV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:42:07.252686+00:00
-- url     : https://prove2.me/submissions/5e3ef9f9-60d4-4134-8519-f338436b2bc5

import Theorems.hex_c3.hex_1e.Thm_Kyprianou_Ch05_unkilledFinitePassageBoundaryAEV1
import Theorems.hex_4c.hex_a8.Thm_Kyprianou_Ch05_monotoneMarkedCrossingClockUniqueV1
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- A lower barrier between prelevel and postlevel has the same finite crossing time. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x y : Real) (hx : 0 < x) (hy : y < x) :
    ∀ᵐ w ∂P, PassageFinite Y death x w →
      Yleft (passageFiniteTime Y death x w) w ≤ y →
      PassageFinite Y death y w ∧
      passageFiniteTime Y death y w = passageFiniteTime Y death x w := by
  have hB := unkilledFinitePassageBoundaryAEV1 P Y Yleft death hKilled hLeft x hx
  filter_upwards [hB,hKilled.1.2,hLeft] with w hb hm hl
  intro hfin hpre
  let t := passageFiniteTime Y death x w
  let f : NNReal → Real := fun s => Y s w
  have ht : 0 < t := (hb hfin).1
  have hpost : y < f t := hy.trans_le (hb hfin).2.1
  have hleft : Yleft t w = Function.leftLim f t := by
    letI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    exact (leftLim_eq_of_tendsto (hl t ht)).symm
  have hclock := monotoneMarkedCrossingClockUniqueV1 f hm y t ht hpost
    (by rw [← hleft]; exact hpre)
  have he : strictUpcrossing Y death y w = (t : WithTop NNReal) := by
    unfold strictUpcrossing
    rw [hKilled.2.2.2.1 rfl w]
    simp only [WithTop.coe_lt_top,true_and]
    exact hclock
  refine ⟨?_,?_⟩
  · unfold PassageFinite
    rw [he]
    exact WithTop.coe_ne_top
  · unfold passageFiniteTime at *
    change (strictUpcrossing Y death y w).untopD 0 = t
    rw [he]
    rfl
