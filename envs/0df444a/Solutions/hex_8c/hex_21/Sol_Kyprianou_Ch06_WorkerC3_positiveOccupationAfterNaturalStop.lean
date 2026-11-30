-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.positiveOccupationAfterNaturalStop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:32:31.826022+00:00
-- url     : https://prove2.me/submissions/54a0a986-8db4-45c8-9199-037b77b1a388

import Theorems.hex_1e.hex_a4.Thm_Kyprianou_Ch06_WorkerC3_maximumOccupationRawPathFunctional
import Theorems.hex_65.hex_b8.Thm_Kyprianou_Ch06_WorkerC3_negativeIrregularPositiveOccupationEveryHorizon
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_e2.hex_97.Thm_Kyprianou_Ch06_cadlagFromPathRegularity
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter Set Topology ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Lower irregularity ensures positive occupation for the restarted
increment path at every finite natural-filtration stopping time. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Iio 0))
    (F : Filtration NNReal inferInstance)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P
      (fun t w => if t = 0 then 0 else X t w) F)
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ) :
    ∀ᵐ w ∂P, τ w ≠ ⊤ → ∀ r : NNReal, 0 < r →
      let Y : NNReal → Ω → ℝ := fun u v => X ((τ v).untopD 0 + u) v - X ((τ v).untopD 0) v
      0 < (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ))))
        ({t | Y t w = runningMaximum Y t w} ∩ Icc 0 r) := by
  classical
  let Y : NNReal → Ω → ℝ := fun t w => if t = 0 then 0 else X t w
  have hY : IsLevyProcess Y P := Bridges.realLevySourceToPublished P X hX
  have hEq := Bridges.genericZeroNormalisation P X hX.2.1
  let T (w : Ω) := (τ w).untopD 0
  have hTm : Measurable T := (WithTop.measurable_untopD 0).comp (hτ.measurable.mono hτ.measurableSpace_le le_rfl)
  let V (w : Ω) (u : NNReal) := Y (T w+u) w-Y (T w) w
  let Z (w : Ω) (u : NNReal) := Y u w
  have hYm (u : NNReal) : Measurable (Y u) := by
    by_cases hu : u = 0 <;> simp [Y,hu,hX.1 u]
  have hZm : Measurable Z := measurable_pi_lambda _ hYm
  obtain ⟨E,hEm,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  have hCadX := cadlagFromPathRegularity P X hX.2.2.2.2
  have hYmrc : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => Y u w) (Ici t) t := by
    filter_upwards [hCadX,hEq] with w hc he t
    have hp : (fun u => Y u w) = fun u => X u w := funext he
    rw [hp]
    exact (hc t).1
  have hVm : AEMeasurable V P := by
    let V' (w : Ω) (u : NNReal) := E (Z w,T w+u)-E (Z w,T w)
    have hm : Measurable V' := by
      apply measurable_pi_lambda
      intro u
      exact (hEm.comp (hZm.prodMk (hTm.add measurable_const))).sub
        (hEm.comp (hZm.prodMk hTm))
    refine hm.aemeasurable.congr ?_
    filter_upwards [hYmrc] with w hw
    funext u
    simp [V',V,Z,hEval _ hw]
  let Q := P.restrict {w | τ w ≠ ⊤}
  have hLaw := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F Y hY hNatural τ hτ T
    (fun w hw => by
      have hn : τ w ≠ ⊤ := by simpa using hw
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hn
      dsimp [T]
      rw [← hv]
      rfl) univ
    (fun s => MeasurableSet.univ.inter (hτ.measurableSet_le s))
  simp only [bne_iff_ne, Set.indicator_univ] at hLaw
  change Measure.map (fun w => ((1:ℝ),V w)) Q =
    (Measure.map (fun _ : Ω => (1:ℝ)) Q).prod (Measure.map Z P) at hLaw
  let μ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
  have hPos := Kyprianou.Ch06.WorkerC3.negativeIrregularPositiveOccupationEveryHorizon P X hX hirr
  have hFixed (r : NNReal) (hr : 0 < r) : ∀ᵐ w ∂P, τ w ≠ ⊤ →
      0 < μ ({t | V w t = runningMaximum (fun u (_ : Unit) => V w u) t ()} ∩ Icc 0 r) := by
    obtain ⟨H,hHm,hH⟩ := Kyprianou.Ch06.WorkerC3.maximumOccupationRawPathFunctional r
    let B : Set (NNReal → ℝ) := {f | H f = 0}
    have hB : MeasurableSet B := measurableSet_eq_fun hHm measurable_const
    have hZzero : P (Z ⁻¹' B) = 0 := by
      have hAE : ∀ᵐ w ∂P, H (Z w) ≠ 0 := by
        filter_upwards [hPos,hCadX,hEq] with w hw hc he
        have hp : Z w = fun u => X u w := funext he
        have hH' := hH (fun u => X u w) hc
        rw [hp,hH']
        exact ne_of_gt (hw r hr)
      apply measure_mono_null (t := {w | ¬ H (Z w) ≠ 0}) _ (ae_iff.mp hAE)
      intro w hw hn
      exact hn hw
    have hRect := congrArg (fun M : Measure (ℝ × (NNReal → ℝ)) => M (univ ×ˢ B)) hLaw
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_const.prodMk (hVm.mono_measure Measure.restrict_le_self)) (MeasurableSet.univ.prod hB),
      Measure.prod_prod, Measure.map_apply hZm hB,hZzero,mul_zero] at hRect
    have hQzero : Q (V ⁻¹' B) = 0 := by
      convert hRect using 1
      congr 1
      ext w
      simp
    have hMeas : NullMeasurableSet (V ⁻¹' B) Q :=
      (hVm.mono_measure Measure.restrict_le_self).nullMeasurable hB
    rw [Measure.restrict_apply₀ hMeas] at hQzero
    have hAE : ∀ᵐ w ∂P, ¬ (w ∈ V ⁻¹' B ∩ {w | τ w ≠ ⊤}) := by
      rw [ae_iff]
      simpa only [not_not, Set.setOf_mem_eq] using hQzero
    filter_upwards [hAE,hCadX,hEq,hX.2.2.2.2] with w hw hc he hreg ht
    have hPath : V w = fun u => X (T w+u) w-X (T w) w := by
      funext u
      change Y (T w+u) w-Y (T w) w = _
      exact congrArg₂ (· - ·) (he (T w+u)) (he (T w))
    have hShift : IsCadlag (V w) := by
      rw [hPath]
      have hR (t : NNReal) := (hreg t).1
      have hL (t : NNReal) (ht : 0 < t) : ∃ y : ℝ,
          Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (𝓝 y) :=
        (hreg t).2.resolve_left (ne_of_gt ht)
      have h := Bridges.shiftedStoppedCadlagV2 (fun u => X u w) (T w) (X (T w) w) 0 ⊤ hR hL
      simp only [ne_eq, not_true_eq_false, false_and, if_false] at h
      intro t
      refine ⟨h.1 t,?_⟩
      by_cases ht0 : t = 0
      · subst t
        simp [IsCadlagAt]
      · exact (h.2 t (pos_iff_ne_zero.mpr ht0))
    have hNe : H (V w) ≠ 0 := fun hz => hw ⟨hz,ht⟩
    rw [← hH _ hShift]
    exact pos_iff_ne_zero.mpr hNe
  let d (n : ℕ) : NNReal := 1 / ((n:NNReal)+1)
  have hc : ∀ᵐ w ∂P, ∀ n, τ w ≠ ⊤ →
      0 < μ ({t | V w t = runningMaximum (fun u (_ : Unit) => V w u) t ()} ∩ Icc 0 (d n)) :=
    ae_all_iff.mpr (fun n => hFixed (d n) (by dsimp [d]; positivity))
  filter_upwards [hc,hEq] with w hw he ht r hr
  obtain ⟨n,hn⟩ : ∃ n, d n < r := exists_nat_one_div_lt hr
  have hPath : V w = fun u => X (T w+u) w-X (T w) w := by
    funext u
    change Y (T w+u) w-Y (T w) w = _
    exact congrArg₂ (· - ·) (he (T w+u)) (he (T w))
  have hh := (hw n ht).trans_le (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc_right hn.le)))
  simpa [hPath,T,runningMaximum] using hh
