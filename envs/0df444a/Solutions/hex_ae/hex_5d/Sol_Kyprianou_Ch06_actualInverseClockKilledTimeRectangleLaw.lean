-- Prove2me | solution 1 for Kyprianou.Ch06.actualInverseClockKilledTimeRectangleLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:07:45.347874+00:00
-- url     : https://prove2.me/submissions/d31b7a59-1909-4d88-bf52-2cbaa3cf9c0f

import Theorems.hex_f8.hex_35.Thm_Kyprianou_Ch06_continuousKilledTimeRectangle
import Theorems.hex_53.hex_ee.Thm_Kyprianou_Ch06_markedKilledLadderRegenerationNatural
import Theorems.hex_0c.hex_46.Thm_Kyprianou_Ch06_closedEntranceZeroOneWithoutCompleteness
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The killed inverse-clock time rectangle law for either admissible clock regime. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∀ (s t : NNReal) (A : Set (NNReal × ℝ)) (B : Set NNReal),
      MeasurableSet A → MeasurableSet B →
      P {w | inverseLocalTime L (s+t) w ≠ ⊤ ∧
        (((inverseLocalTime L s w).untopD 0,
          runningMaximum X ((inverseLocalTime L s w).untopD 0) w) ∈ A ∧
        (inverseLocalTime L (s+t) w).untopD 0 -
          (inverseLocalTime L s w).untopD 0 ∈ B)} =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧
        ((inverseLocalTime L s w).untopD 0,
          runningMaximum X ((inverseLocalTime L s w).untopD 0) w) ∈ A} *
      P {w | inverseLocalTime L t w ≠ ⊤ ∧
        (inverseLocalTime L t w).untopD 0 ∈ B} := by
  rcases closedEntranceZeroOneWithoutCompleteness P X hX with hr | hi
  · exact continuousKilledTimeRectangle P X hX L F hL (hL.2.2.2.2.2.2.1 hr)
  have hMarked := hL.2.2.2.2.2.2.2 hi
  let Xc : NNReal → NullMeasurableSpace Omega P → ℝ := X
  let Lc : NNReal → NullMeasurableSpace Omega P → NNReal := L
  let Fc : NNReal → MeasurableSpace (NullMeasurableSpace Omega P) := F
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hmap (f : Omega → ℝ) (hf : Measurable f) :
      P.completion.map (fun w : NullMeasurableSpace Omega P => f w) = P.map f := by
    have hm : Measurable (fun w : NullMeasurableSpace Omega P => f w) :=
      fun _ hs => (hf hs).nullMeasurableSet
    ext A hA
    rw [Measure.map_apply hm hA,Measure.map_apply hf hA]
    rfl
  have hXc : IsRealLevyProcess P.completion Xc := by
    refine ⟨fun t _ h => (hX.1 t h).nullMeasurableSet,hX.2.1,?_,hX.2.2.2.1,hX.2.2.2.2⟩
    intro s t
    change P.completion.map (fun w : NullMeasurableSpace Omega P => X (s+t) w-X s w) =
      P.completion.map (fun w : NullMeasurableSpace Omega P => X t w)
    calc
      _ = P.map (fun w => X (s+t) w-X s w) :=
        hmap (fun w => X (s+t) w-X s w) ((hX.1 (s+t)).sub (hX.1 s))
      _ = P.map (X t) := hX.2.2.1 s t
      _ = _ := (hmap (X t) (hX.1 t)).symm
  have hFc : IsFiltration Fc := by
    refine ⟨hL.1.1,?_⟩
    intro t A hA
    exact (hL.1.2 t A hA).nullMeasurableSet
  have hLc : IsAdmissibleLocalTimeAtMaximum P.completion Fc Xc Lc := by
    refine ⟨hFc,hL.2.1,hL.2.2.1,hL.2.2.2.1,hL.2.2.2.2.1,
      hL.2.2.2.2.2.1,hL.2.2.2.2.2.2.1,?_⟩
    intro hir
    obtain ⟨lambda,hl,marks,hm,hTail,hInd,hCross,hCount⟩ := hL.2.2.2.2.2.2.2 hir
    exact ⟨lambda,hl,marks,fun i _ h => (hm i h).nullMeasurableSet,
      hTail,hInd,hCross,hCount⟩
  have hMarkedc : IsIndependentlyMarkedMaximumClock P.completion Xc Lc := by
    obtain ⟨lambda,hl,marks,hm,hTail,hInd,hCross,hCount⟩ := hMarked
    exact ⟨lambda,hl,marks,fun i _ h => (hm i h).nullMeasurableSet,
      hTail,hInd,hCross,hCount⟩
  have hrect : ∀ (s t : NNReal) (A : Set (NNReal × ℝ)) (B : Set NNReal),
      MeasurableSet A → MeasurableSet B →
      P.completion {w | inverseLocalTime Lc (s+t) w ≠ ⊤ ∧
        (((inverseLocalTime Lc s w).untopD 0,
          runningMaximum Xc ((inverseLocalTime Lc s w).untopD 0) w) ∈ A ∧
        (inverseLocalTime Lc (s+t) w).untopD 0 -
          (inverseLocalTime Lc s w).untopD 0 ∈ B)} =
      P.completion {w | inverseLocalTime Lc s w ≠ ⊤ ∧
        ((inverseLocalTime Lc s w).untopD 0,
          runningMaximum Xc ((inverseLocalTime Lc s w).untopD 0) w) ∈ A} *
      P.completion {w | inverseLocalTime Lc t w ≠ ⊤ ∧
        (inverseLocalTime Lc t w).untopD 0 ∈ B} := by
    let O := NullMeasurableSpace Omega P
    let M := P.completion
    let T (r : NNReal) (w : O) := inverseLocalTime Lc r w
    let Y (r : NNReal) (w : O) :=
      ((T r w).untopD 0,(runningMaximum Xc ((T r w).untopD 0) w).toNNReal)
    let S (r : NNReal) : Set O := {w | T r w ≠ ⊤}
    obtain ⟨G,Z,R,hG,hGm,hZ,hR,hZeq,hReq,hReg⟩ :=
      markedKilledLadderRegenerationNatural M Fc Xc Lc hXc hLc hMarkedc
    have hn : ∀ᵐ w ∂M, ∀ t, 0 ≤ runningMaximum Xc t w := by
      filter_upwards [Bridges.genericCadlag M Xc hXc.2.2.2.2,hXc.2.1] with w hw hz
      intro t
      have hb : BddAbove ((fun s => Xc s w) '' Icc 0 t) := by
        simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun s => Xc s w) hw 1 t
      rw [runningMaximum,← hz]
      exact le_csSup hb ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    intro s t A B hA hB
    let A' : Set (NNReal × NNReal) := (fun a : NNReal × NNReal => (a.1,(a.2:ℝ))) ⁻¹' A
    let B' : Set (NNReal × NNReal) := Prod.fst ⁻¹' B
    have hA' : MeasurableSet A' := (show Measurable (fun a : NNReal × NNReal =>
      (a.1,(a.2:ℝ))) by fun_prop) hA
    have hB' : MeasurableSet B' := measurable_fst hB
    have he := hReg s t (Z s ⁻¹' A') (hZ s hA') B' hB'
    have hleft : (Z s ⁻¹' A' ∩ R (s+t) ∩ {w | Z (s+t) w-Z s w ∈ B'} : Set O) =ᵐ[M]
        {w | T (s+t) w ≠ ⊤ ∧
          (((T s w).untopD 0,runningMaximum Xc ((T s w).untopD 0) w) ∈ A ∧
            (T (s+t) w).untopD 0 - (T s w).untopD 0 ∈ B)} := by
      filter_upwards [hn,hZeq s,hZeq (s+t),hReq (s+t)] with w hw hs ht hr
      apply propext
      change ((Z s w ∈ A' ∧ w ∈ R (s+t)) ∧ Z (s+t) w-Z s w ∈ B') ↔ _
      change Z s w = Y s w at hs
      change Z (s+t) w = Y (s+t) w at ht
      change (w ∈ R (s+t)) = (T (s+t) w ≠ ⊤) at hr
      rw [hs,ht,hr]
      change (((((T s w).untopD 0,
        ((runningMaximum Xc ((T s w).untopD 0) w).toNNReal:ℝ)) ∈ A) ∧
        T (s+t) w ≠ ⊤) ∧
        (T (s+t) w).untopD 0 - (T s w).untopD 0 ∈ B) ↔
        (T (s+t) w ≠ ⊤ ∧
          (((T s w).untopD 0,runningMaximum Xc ((T s w).untopD 0) w) ∈ A ∧
            (T (s+t) w).untopD 0 - (T s w).untopD 0 ∈ B))
      rw [Real.coe_toNNReal _ (hw _)]
      tauto
    have hright : (Z s ⁻¹' A' ∩ R s : Set O) =ᵐ[M]
        {w | T s w ≠ ⊤ ∧ ((T s w).untopD 0,runningMaximum Xc ((T s w).untopD 0) w) ∈ A} := by
      filter_upwards [hn,hZeq s,hReq s] with w hw hs hr
      apply propext
      change (Z s w ∈ A' ∧ w ∈ R s) ↔ _
      change Z s w = Y s w at hs
      change (w ∈ R s) = (T s w ≠ ⊤) at hr
      rw [hs,hr]
      change (((T s w).untopD 0,
        ((runningMaximum Xc ((T s w).untopD 0) w).toNNReal:ℝ)) ∈ A ∧ T s w ≠ ⊤) ↔
        (T s w ≠ ⊤ ∧ ((T s w).untopD 0,runningMaximum Xc ((T s w).untopD 0) w) ∈ A)
      rw [Real.coe_toNNReal _ (hw _),and_comm]
    have hfresh : (R t ∩ Z t ⁻¹' B' : Set O) =ᵐ[M] {w | T t w ≠ ⊤ ∧ (T t w).untopD 0 ∈ B} := by
      filter_upwards [hZeq t,hReq t] with w hz hr
      apply propext
      change (w ∈ R t ∧ Z t w ∈ B') ↔ _
      change Z t w = Y t w at hz
      change (w ∈ R t) = (T t w ≠ ⊤) at hr
      rw [hz,hr]
      rfl
    rw [measure_congr hleft,measure_congr hright,measure_congr hfresh] at he
    exact he
  exact hrect
