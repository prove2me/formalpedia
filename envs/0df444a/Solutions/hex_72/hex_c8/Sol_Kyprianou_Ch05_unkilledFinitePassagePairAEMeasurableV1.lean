-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledFinitePassagePairAEMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:03:38.941923+00:00
-- url     : https://prove2.me/submissions/e1fd03ff-93b0-4775-b4e8-3492b0f03daf

import Theorems.hex_09.hex_5a.Thm_Kyprianou_Ch05_monotonePassageClockBorelV1
import Theorems.hex_d2.hex_e8.Thm_Kyprianou_Ch05_passageBoundaryBorelVersionsV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Theorems.hex_b1.hex_8f.Thm_Kyprianou_Ch05_monotoneStrictPassageBoundaryV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

/-- Almost sure finite passage gives measurable scaled coordinates. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x)
    (hFinite : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    AEMeasurable (fun w : Omega =>
      (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x)) P := by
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
  filter_upwards [hFinite,hKilled.1.2,hKilled.1.1.cadlag_ae,hLeft] with w hfin hmono hc hl
  let f := W w
  have hz : f 0 = 0 := congrFun hKilled.1.1.start_zero w
  have hTe := hT f hmono hz
  have hclock := strictKilledClockFromUnkilledV1 Y death x w (T f) hTe
  have hd : death w = ⊤ := hKilled.2.2.2.1 rfl w
  rw [hd] at hclock
  have hTf : T f ≠ ⊤ := by
    intro htop
    rw [htop] at hclock
    simp at hclock
    exact hfin hclock
  have hk : (strictUpcrossing Y death x w : ENNReal) = T f := by
    split at hclock
    · exact hclock
    · exact False.elim (hfin hclock)
  have ht : passageFiniteTime Y death x w = (T f).toNNReal :=
    congrArg ENNReal.toNNReal hk
  have hb := monotoneStrictPassageBoundaryV1 f hmono hz (fun s => (hc s).1)
    x hx (T f) hTe hTf
  have hleft : Yleft (T f).toNNReal w = Function.leftLim f (T f).toNNReal := by
    letI : (nhdsWithin (T f).toNNReal (Iio (T f).toNNReal)).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0,hb.1⟩
    exact (leftLim_eq_of_tendsto (hl _ hb.1)).symm
  change ((R f-x)/x,(x-L f)/x) =
    (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x)
  rw [passageOvershoot,passageUndershoot,ht,hReq f (hc (t f)).1,
    hLeq f hb.1 hmono,hleft]
