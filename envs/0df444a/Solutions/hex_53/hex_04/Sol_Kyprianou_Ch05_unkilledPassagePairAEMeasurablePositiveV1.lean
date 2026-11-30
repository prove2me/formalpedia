-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPassagePairAEMeasurablePositiveV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:32:24.435991+00:00
-- url     : https://prove2.me/submissions/e7fbd6cd-80b1-48a9-a28e-3a286b53d074

import Theorems.hex_09.hex_5a.Thm_Kyprianou_Ch05_monotonePassageClockBorelV1
import Theorems.hex_d2.hex_e8.Thm_Kyprianou_Ch05_passageBoundaryBorelVersionsV1
import Theorems.hex_b2.hex_65.Thm_Kyprianou_Ch05_unkilledPositivePassageClockIdentificationV1
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
import Theorems.hex_21.hex_a1.Thm_Kyprianou_Ch05_unkilledPassageAlmostSureV1
import Theorems.hex_0f.hex_3f.Thm_Kyprianou_Ch05_monotonePositiveBarrierClockPosV1
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Positive-level overshoot and undershoot pair is almost surely measurable. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P)
    (x : Real) (hx : 0 < x) :
    AEMeasurable (fun w => (passageOvershoot Y death x w,
      passageUndershoot Y Yleft death x w)) P := by
  obtain ⟨T,hTm,hT⟩ := monotonePassageClockBorelV1 x hx
  let t : (NNReal → Real) → NNReal := fun f => (T f).toNNReal
  obtain ⟨R,L,hR,hL,hReq,hLeq⟩ :=
    passageBoundaryBorelVersionsV1 t (ENNReal.measurable_toNNReal.comp hTm)
  let F : Omega → (NNReal → Real) := fun w s => Y s w
  have hF : AEMeasurable F P :=
    Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 P Y hKilled.1.1
  have hG : Measurable (fun f => (R f-x,x-L f)) :=
    (hR.sub_const x).prodMk (hL.const_sub x)
  apply (hG.comp_aemeasurable hF).congr
  filter_upwards [hKilled.1.2,hKilled.1.1.cadlag_ae,hLeft,
    unkilledPassageAlmostSureV1 P Y death hKilled hFiniteMean hPositiveMean x] with w hm hc hl hfin
  let f := F w
  have hz : f 0 = 0 := congrFun hKilled.1.1.start_zero w
  obtain ⟨hTop,htime⟩ :=
    unkilledPositivePassageClockIdentificationV1 P Y death hKilled x w
      (T f) (hT f hm hz) hfin
  change passageFiniteTime Y death x w = t f at htime
  have hpos : 0 < t f :=
    ENNReal.toNNReal_pos
      (monotonePositiveBarrierClockPosV1 f hm hz (hc 0).1 x hx (T f) (hT f hm hz)) hTop
  letI : (nhdsWithin (t f) (Iio (t f))).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
  have hl' : Yleft (t f) w = Function.leftLim f (t f) :=
    (leftLim_eq_of_tendsto (hl (t f) hpos)).symm
  change (R f-x,x-L f) = _
  simp only [passageOvershoot, passageUndershoot, htime, hReq f (hc (t f)).1,
    hLeq f hpos hm, ← hl'] <;> rfl
