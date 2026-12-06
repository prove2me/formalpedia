-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.sourceWeakExtendedHorizon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:53:07.801952+00:00
-- url     : https://prove2.me/submissions/826817e8-1ba9-4425-85dc-3d4e6b17c058

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_ff.hex_34.Thm_Kyprianou_Ch09_McKean_compactAndDriftPathBounds
import Theorems.hex_fc.hex_6f.Thm_Kyprianou_Ch09_McKean_allTimeExtremumStabilization
import Theorems.hex_9f.hex_ef.Thm_Kyprianou_Ch09_McKean_actualHorizonPushforward
import Theorems.hex_f8.hex_39.Thm_Kyprianou_Ch09_McKean_positiveRateExponentialHorizonFinite
import Theorems.hex_d7.hex_b0.Thm_Kyprianou_Ch09_AppellLane_sourceWeakPassageAdmissibleStop
import Theorems.hex_dd.hex_2e.Thm_Kyprianou_Ch09_AppellLane_weakPassageIffRunningMaximum
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

/-- Weak upper passage before a genuine exponential horizon is equivalent,
apart from finite ties, to the running maximum reaching the level.
The zero-discount horizon is kept at infinity rather than truncated. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q a : ℝ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hDomain : Exercise91Domain P ν X q e) :
    let M := ν.map e
    let τ := firstWeakAbove X a
    ∀ᵐ p : Ω × WithTop ℝ≥0 ∂(P.prod M),
      (τ p.1 = ⊤ ∨ τ p.1 ≠ p.2) →
      (a ≤ pathSupAt X p.2 p.1 ↔ τ p.1 < p.2) := by
  intro M τ
  obtain ⟨hMProb,hM⟩ := Kyprianou.Ch09.McKean.actualHorizonPushforward ν q e hClock hDomain.1
  haveI : IsProbabilityMeasure M := hMProb
  have hGeom : ∀ᵐ w ∂P, ∀ T : ℝ≥0, BddBelow ((fun s => X s w) '' Icc 0 T) ∧
      BddAbove ((fun s => X s w) '' Icc 0 T) := by
    filter_upwards [hX.1.cadlag_ae] with w hw
    exact (Kyprianou.Ch09.McKean.compactAndDriftPathBounds (fun t => X t w)
      (fun t => (hw t).1) (fun t => (hw t).2)).1
  have hIcc (T : ℝ≥0) : Icc (0 : ℝ≥0) T = Iic T := by ext s; simp
  have hStop a := Kyprianou.Ch09.AppellLane.sourceWeakPassageAdmissibleStop P F X hX a
  have hWeak : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      a ≤ pathSupAt X (t : WithTop ℝ≥0) w ↔ τ w ≤ (t : WithTop ℝ≥0) :=
    Kyprianou.Ch09.AppellLane.weakPassageIffRunningMaximum P F X hX hStop a
      (hGeom.mono fun _ h t => hIcc t ▸ (h t).2)
  rcases hDomain.2 with hq | ⟨hq, hDrift⟩
  · have hP := Kyprianou.Ch09.McKean.positiveRateExponentialHorizonFinite M q hq hM
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hWeak,
      Measure.quasiMeasurePreserving_snd.ae hP] with p hw hp ht
    generalize hR : p.2 = R at *
    induction R using WithTop.recTopCoe with
    | top => exact (hp.2 rfl).elim
    | coe T =>
      rw [hw T]
      have hTie : τ p.1 ≠ (T : WithTop ℝ≥0) := by
        rcases ht with ht | ht
        · rw [ht]
          exact WithTop.top_ne_coe
        · exact ht
      exact ⟨fun h => lt_of_le_of_ne h hTie,le_of_lt⟩
  · have hEtop : ∀ᵐ η ∂ν, e η = ⊤ := by
      rcases hDomain.1 with hzero | ⟨hp,_⟩
      · exact hzero.2
      · exact (hp.ne' hq).elim
    have hMtop : ∀ᵐ r ∂M, r = ⊤ :=
      (ae_map_iff hClock (measurableSet_singleton _)).mpr hEtop
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGeom,
      Measure.quasiMeasurePreserving_fst.ae hWeak, Measure.quasiMeasurePreserving_fst.ae hDrift,
      Measure.quasiMeasurePreserving_snd.ae hMtop] with p hg hw hd ht _
    rw [ht]
    let f := fun t => X t p.1
    obtain ⟨T,hBdd,hEq⟩ := (Kyprianou.Ch09.McKean.allTimeExtremumStabilization f
      (congrFun hX.1.start_zero _) hg).2 hd
    have hTop : pathSupAt X ⊤ p.1 = sSup (range f) := by
      have hSet : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ⊤} = univ := by
        ext s
        change (s : WithTop ℝ≥0) ≤ ⊤ ↔ True
        exact iff_of_true le_top trivial
      unfold pathSupAt
      rw [hSet, image_univ]
    have hFin (t : ℝ≥0) : pathSupAt X (t : WithTop ℝ≥0) p.1 = sSup (f '' Iic t) := by
      have hSet : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Iic t := by
        ext s
        exact WithTop.coe_le_coe
      unfold pathSupAt
      rw [hSet]
    refine ⟨?_,?_⟩
    · intro h
      rw [hTop,hEq,hIcc T,← hFin] at h
      exact ((hw T).mp h).trans_lt (WithTop.coe_lt_top T)
    · intro h
      have hn : τ p.1 ≠ ⊤ := h.ne
      lift τ p.1 to ℝ≥0 using hn with t ht'
      have hA : a ≤ pathSupAt X (t : WithTop ℝ≥0) p.1 := (hw t).mpr le_rfl
      rw [hFin] at hA
      rw [hTop]
      exact hA.trans (csSup_le_csSup hBdd ⟨f 0,0,mem_Iic.mpr zero_le,rfl⟩ (image_subset_range _ _))
