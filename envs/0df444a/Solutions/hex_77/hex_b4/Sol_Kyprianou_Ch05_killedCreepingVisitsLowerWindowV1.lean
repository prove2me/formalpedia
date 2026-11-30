-- Prove2me | solution 1 for Kyprianou.Ch05.killedCreepingVisitsLowerWindowV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:01:36.958632+00:00
-- url     : https://prove2.me/submissions/0849fc11-be62-4d99-8dfe-9a623bc04ee4

import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_06.hex_23.Thm_Kyprianou_Ch05_noLandingByJumpInfiniteActivity
import Theorems.hex_01.hex_2c.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoInfiniteActivityV1
import Theorems.hex_35.hex_7a.Thm_Kyprianou_Ch05_killedClockSurvivesIffFiniteV1
import Theorems.hex_b1.hex_8f.Thm_Kyprianou_Ch05_monotoneStrictPassageBoundaryV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- M8 excludes exact jump landing at x. Thus a surviving exact upper hit has left limit x and visits every positive backward window strictly before that hit. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤)
    (r x : ℝ) (hr : 0 < r) (hrx : r < x) :
    ∀ᵐ w ∂P, (PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0) →
      ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x := by
  obtain ⟨T,_,hT⟩ := jointMonotonePassageClockBorelV1
  have hx : 0 < x := hr.trans hrx
  have hno : ∀ᵐ w ∂P, ¬ (PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0 ∧
      0 < passageUndershoot Y Yleft death x w) :=
    ae_iff.mpr (by
      simpa only [not_not] using (noLandingByJumpInfiniteActivity P Y Yleft death eta d Pi Phi
        hKilled hTriplet hLaplaceLaw hLeft hInfinite x hx))
  have hstrict := killedSubordinatorStrictMonoInfiniteActivityV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hInfinite
  filter_upwards [hno,hstrict,hKilled.1.1.cadlag_ae,hLeft] with w hn hm hc hl
  intro hw
  let f : NNReal → ℝ := fun t => Y t w
  let u := T (x,f)
  let t := u.toNNReal
  have hz : f 0 = 0 := congrFun hKilled.1.1.start_zero w
  have hTu := hT x f hx hm.monotone hz
  have hclock := killedClockSurvivesIffFiniteV1 Y death x w u hTu
  have hd := hclock.1.mp hw.1
  have hfin : u ≠ ⊤ := ne_of_lt (hd.trans_le le_top)
  have ht : passageFiniteTime Y death x w = t := hclock.2 hd
  have hb := monotoneStrictPassageBoundaryV1 f hm.monotone hz (fun s => (hc s).1) x hx u hTu hfin
  have hpost : f t = x := by
    have h := hw.2
    unfold passageOvershoot at h
    rw [ht] at h
    exact sub_eq_zero.mp h
  letI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hb.1⟩
  have hlim := hl t hb.1
  have hleft : Yleft t w = Function.leftLim f t :=
    tendsto_nhds_unique hlim (hm.monotone.tendsto_leftLim t)
  have hle : Yleft t w ≤ x := by rw [hleft]; exact hb.2.2.2
  have hge : x ≤ Yleft t w := by
    by_contra! hh
    have hu : 0 < passageUndershoot Y Yleft death x w := by
      unfold passageUndershoot
      rw [ht]
      exact sub_pos.mpr hh
    exact hn ⟨hw.1,hw.2,hu⟩
  have heq : Yleft t w = x := le_antisymm hle hge
  rw [heq] at hlim
  have hev : ∀ᶠ s in nhdsWithin t (Iio t), r < f s :=
    hlim.eventually (Ioi_mem_nhds hrx)
  have hbelow : ∀ᶠ s in nhdsWithin t (Iio t), s ∈ Iio t := self_mem_nhdsWithin
  obtain ⟨s,hs,hsr⟩ := (hbelow.and hev).exists
  have hst : s < t := hs
  refine ⟨s,?_,hsr.le,?_⟩
  · change (s : ENNReal) < (death w : ENNReal)
    have hs' : (s : ENNReal) < u := by
      rw [← ENNReal.coe_toNNReal hfin,ENNReal.coe_lt_coe]
      exact hst
    exact hs'.trans hd
  · rw [← hpost]
    exact hm hst
