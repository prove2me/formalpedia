-- Prove2me | solution 1 for Kyprianou.Ch05.positivePassagePairAEMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:25:29.341377+00:00
-- url     : https://prove2.me/submissions/a8b76f39-3898-4ff9-af00-6a7472dfec4e

import Theorems.hex_09.hex_5a.Thm_Kyprianou_Ch05_monotonePassageClockBorelV1
import Theorems.hex_d2.hex_e8.Thm_Kyprianou_Ch05_passageBoundaryBorelVersionsV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Theorems.hex_d4.hex_b6.Thm_Kyprianou_Ch05_killedMarkedEventAtClockV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

/-- Almost-everywhere measurability of the passage pair on the full positive crossing event. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x)
    (hFull : ∀ᵐ w ∂P, PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageOvershoot Y death x w ∈ Ioi 0 ∧
      passageUndershoot Y Yleft death x w ∈ Ioc 0 x) :
    AEMeasurable (fun w : Omega =>
      (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x)) P := by
  classical
  obtain ⟨T,hTm,hT⟩ := monotonePassageClockBorelV1 x hx
  let t : (NNReal → Real) → NNReal := fun f => (T f).toNNReal
  obtain ⟨R,L,hR,hL,hReq,hLeq⟩ := passageBoundaryBorelVersionsV1 t
    (ENNReal.measurable_toNNReal.comp hTm)
  let W : Omega → (NNReal → Real) := fun w s => Y s w
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  have hm : Measurable (fun f : NNReal → Real => ((R f-x)/x,(x-L f)/x)) := by fun_prop
  apply (hm.comp_aemeasurable hW).congr
  filter_upwards [hFull,hKilled.1.2,hKilled.1.1.cadlag_ae,hLeft] with w hE hmono hc hl
  let f := W w
  have hz : f 0 = 0 := congrFun hKilled.1.1.start_zero w
  have hclock := strictKilledClockFromUnkilledV1 Y death x w (T f) (hT f hmono hz)
  have hleft (s : NNReal) (hs : 0 < s) : Yleft s w = Function.leftLim f s := by
    letI : (nhdsWithin s (Iio s)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
    exact (leftLim_eq_of_tendsto (hl s hs)).symm
  have hB : Ioc (0 : Real) x ⊆ Icc 0 x := fun _ h => ⟨h.1.le,h.2⟩
  have he := (killedMarkedEventAtClockV1 Y Yleft death x hx w (Ioi 0) (Ioc 0 x)
    hB hz (T f) hclock hleft).mp hE
  have ht : passageFiniteTime Y death x w = t f := by
    rw [if_pos he.2] at hclock
    exact congrArg ENNReal.toNNReal hclock
  change ((R f-x)/x,(x-L f)/x) =
    (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x)
  rw [passageOvershoot,passageUndershoot,ht,hReq f (hc (t f)).1,
    hLeq f he.1.1 hmono,hleft (t f) he.1.1]
