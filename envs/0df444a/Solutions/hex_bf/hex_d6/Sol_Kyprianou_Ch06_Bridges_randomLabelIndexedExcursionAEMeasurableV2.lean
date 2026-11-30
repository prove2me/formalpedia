-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.randomLabelIndexedExcursionAEMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:53:55.831721+00:00
-- url     : https://prove2.me/submissions/5cb56353-7a7b-46ad-abc3-ce9c72178247

import Theorems.hex_df.hex_f5.Thm_Kyprianou_Ch06_Bridges_optionalExcursionLiftAEMeasurableV2
import Theorems.hex_eb.hex_b2.Thm_Kyprianou_Ch06_Bridges_excursionStoppedPathCoordinatesMeasurableV2
import Theorems.hex_4d.hex_9b.Thm_Kyprianou_Ch06_Bridges_randomLevelInverseClockAEMeasurableV2
import Theorems.hex_4c.hex_0d.Thm_Kyprianou_Ch06_Bridges_randomLevelLeftInverseClockAEMeasurableV2
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_03.hex_eb.Thm_Kyprianou_Ch06_Bridges_excursionDepthDenseCoordinatesV2
import Theorems.hex_33.hex_c6.Thm_Kyprianou_Ch06_Bridges_liftValidIndexedExcursionV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Random measurable clock labels determine measurable optional marks. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (s : Omega → NNReal)
    (hL : ∀ t, Measurable (L t)) (hs : AEMeasurable s P)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => L t w))
    (hv : ∀ᵐ w ∂P, ∀ z : ExcursionMarkDataV2,
      indexedExcursionDataV2 X L (s w) w = some z → ValidExcursionMarkV2 z) :
    AEMeasurable (fun w => indexedExcursionV2 X L (s w) w) P := by
  classical
  let a := fun w => excursionInverseClockLeftV2 L (s w) w
  let b := fun w => excursionInverseClockV2 L (s w) w
  have ha := Bridges.randomLevelLeftInverseClockAEMeasurableV2 P L s hL hs hm
  have hb := Bridges.randomLevelInverseClockAEMeasurableV2 P L s hL hs hm
  let life : Omega → WithTop NNReal := fun w => if b w = ⊤ then ⊤ else
    (((b w).untopD 0 - (a w).untopD 0 : NNReal) : WithTop NNReal)
  let path (w : Omega) (r : NNReal) :=
    if life w ≠ ⊤ ∧ (life w).untopD 0 ≤ r then
      runningMaximum X ((b w).untopD 0) w - runningMaximum X ((a w).untopD 0) w
    else X ((a w).untopD 0+r) w - runningMaximum X ((a w).untopD 0) w
  obtain ⟨hl,hp⟩ : Measurable life ∧ Measurable path :=
    Bridges.excursionStoppedPathCoordinatesMeasurableV2 P X hX a b ha hb
  let q := TopologicalSpace.denseSeq NNReal
  let depth (w : Omega) := ⨆ n : Nat,
    if 0 < q n ∧ (q n : WithTop NNReal) < life w
    then ENNReal.ofReal (-path w (q n)) else 0
  have hd : Measurable depth := Measurable.iSup fun n => by
    by_cases hn : 0 < q n
    · simp only [hn,true_and]
      exact Measurable.ite (measurableSet_lt measurable_const hl)
        (ENNReal.measurable_ofReal.comp ((measurable_pi_apply (q n)).comp hp).neg)
        measurable_const
    · simp only [hn,false_and,if_false]
      exact measurable_const
  have hma := Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX
    (fun w => (a w).untopD 0) ((WithTop.measurable_untopD 0).comp_aemeasurable ha)
  have hmb := Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX
    (fun w => (b w).untopD 0) ((WithTop.measurable_untopD 0).comp_aemeasurable hb)
  let H := fun w => (runningMaximum X ((b w).untopD 0) w -
    runningMaximum X ((a w).untopD 0) w).toNNReal
  have hH : Measurable H :=
    continuous_real_toNNReal.measurable.comp (aemeasurable_iff_measurable.mp (hmb.sub hma))
  let terminal (w : Omega) : Option NNReal :=
    if life w = ⊤ then none else some (path w ((life w).untopD 0)).toNNReal
  have ht : Measurable terminal := by
    have hsome : Measurable (Option.some : NNReal → Option NNReal) := by
      unfold instMeasurableOptionExcursionV2
      exact measurable_comap_iff.mpr measurable_inl
    have he : terminal = fun w => if life w = ⊤ then none else some (H w) := by
      funext w
      by_cases h : life w = ⊤
      · rw [show terminal w = none from if_pos h,if_pos h]
      · simp [terminal,h,path,H] <;> rfl
    rw [he]
    exact Measurable.ite (measurableSet_eq_fun hl measurable_const)
      measurable_const (hsome.comp hH)
  let f : Omega → ExcursionMarkDataV2 := fun w => (path w,life w,depth w,terminal w)
  have hf : Measurable f := hp.prodMk (hl.prodMk (hd.prodMk ht))
  let E := {w | a w < b w}
  have hE : MeasurableSet E := measurableSet_lt
    (aemeasurable_iff_measurable.mp ha) (aemeasurable_iff_measurable.mp hb)
  apply Bridges.optionalExcursionLiftAEMeasurableV2 P E hE f hf
    (fun w => indexedExcursionV2 X L (s w) w)
  filter_upwards [hv] with w hw
  constructor
  · intro he
    let z : ExcursionMarkDataV2 := (path w,life w,
      ⨆ r : {r : NNReal // 0 < r ∧ (r : WithTop NNReal) < life w},
        ENNReal.ofReal (-path w r.val),terminal w)
    have hz : indexedExcursionDataV2 X L (s w) w = some z := by
      unfold indexedExcursionDataV2
      dsimp only
      rw [if_pos (show a w < b w from he)]
    have hvz := hw z hz
    have hzf : z = f w := by
      dsimp [z,f,depth]
      have h := Bridges.excursionDepthDenseCoordinatesV2 (path w) (life w) q
        (TopologicalSpace.denseRange_denseSeq NNReal) hvz.2.2.1
      exact congrArg (fun d : ENNReal => (path w,life w,d,terminal w)) h
    obtain ⟨m,hmv,hmi⟩ := Bridges.liftValidIndexedExcursionV2 X L (s w) w z hz hvz
    exact ⟨m,hmi,hmv.trans hzf⟩
  · intro he
    unfold indexedExcursionV2 indexedExcursionDataV2
    dsimp only
    rw [if_neg (show ¬ a w < b w from he)]
    rfl
