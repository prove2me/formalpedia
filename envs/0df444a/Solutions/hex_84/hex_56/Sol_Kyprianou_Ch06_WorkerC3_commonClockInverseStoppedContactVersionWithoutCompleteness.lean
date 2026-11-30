-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.commonClockInverseStoppedContactVersionWithoutCompleteness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T08:12:08.501316+00:00
-- url     : https://prove2.me/submissions/96e82900-64f9-4277-a30f-ee94b4a86d3f

import Theorems.hex_ad.hex_cf.Thm_Kyprianou_Ch06_WorkerC3_rawFiltrationRightEnvelope
import Theorems.hex_89.hex_e9.Thm_Kyprianou_Ch06_WorkerC_inverseClockStopVersionWithoutCompleteness
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- A measurable stopping-time version of the inverse of the sum of two
continuous maximum clocks is attained at maximum contact almost surely,
without completing the filtration. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L L' : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hF : IsFiltration F)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hL' : IsContinuousLocalTimeAtMaximum P F X L') (r : NNReal) :
    let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
    let C (t : NNReal) (w : Omega) := L t w + L' t w
    ∃ T : Omega → WithTop NNReal,
      IsStopTime G T ∧
      (∀ᵐ w ∂P, T w = inverseLocalTime C r w) ∧
      P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
        runningMaximum X ((T w).untopD 0) w} = 0 := by
  classical
  dsimp only
  let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
  let C (t : NNReal) (w : Omega) := L t w + L' t w
  have hGF : IsFiltration G := (WorkerC3.rawFiltrationRightEnvelope F hF).1
  have hGR : IsRightContinuousFiltration G := (WorkerC3.rawFiltrationRightEnvelope F hF).2.1
  have hFG : ∀ t, F t ≤ G t := (WorkerC3.rawFiltrationRightEnvelope F hF).2.2.1
  have hLA (t : NNReal) : @Measurable Omega NNReal (G t) inferInstance (L t) :=
    (hL.2.1 t).mono (hFG t) le_rfl
  have hL'A (t : NNReal) : @Measurable Omega NNReal (G t) inferInstance (L' t) :=
    (hL'.2.1 t).mono (hFG t) le_rfl
  have hGood : ∀ᵐ w ∂P, Continuous (fun t => C t w) ∧
      Monotone (fun t => C t w) ∧ C 0 w = 0 ∧
      HasLocalTimeSupportAtMaximum X C w := by
    filter_upwards [hL.2.2.1,hL'.2.2.1] with w hl hl'
    refine ⟨hl.1.add hl'.1,fun a b hab => add_le_add (hl.2.1 hab) (hl'.2.1 hab),?_,?_⟩
    · simp [C,hl.2.2.1,hl'.2.2.1]
    · obtain ⟨f,hf,hs⟩ := hl.2.2.2
      obtain ⟨g,hg,ht⟩ := hl'.2.2.2
      refine ⟨f+g,?_,?_⟩
      · intro t
        simp [C,StieltjesFunction.add_apply,hf,hg]
      · simp only [hl.2.2.1,hl'.2.2.1,NNReal.coe_zero,ENNReal.ofReal_zero,
          zero_smul,add_zero] at hs ht
        simp [C,hl.2.2.1,hl'.2.2.1,StieltjesFunction.measure_add,
          Measure.support_add,hs,ht]
  have hCA (t : NNReal) : @Measurable Omega NNReal (G t) inferInstance (C t) :=
    (hLA t).add (hL'A t)
  obtain ⟨V,hVm,hStop,hExact⟩ :=
    WorkerC.inverseClockStopVersionWithoutCompleteness G hGF hGR C hCA
  have hEq : ∀ᵐ w ∂P, V (r,w) = inverseLocalTime C r w := by
    filter_upwards [hGood] with w hw
    exact hExact w hw.2.1 r
  have hContact : ∀ᵐ w ∂P,
      V (r,w) = ⊤ ∨
        X ((V (r,w)).untopD 0) w = runningMaximum X ((V (r,w)).untopD 0) w := by
    filter_upwards [hGood,hX.2.2.2.2,hEq] with w hw hx he
    by_cases hfin : V (r,w) = ⊤
    · exact Or.inl hfin
    · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hT : inverseLocalTime C r w = (u : WithTop NNReal) := by
        rw [← he]
        exact hu.symm
      have hlev := (WorkerC.continuousInverseRestart C w hw.2.1 hw.1
        hw.2.2.1 r u hT).1
      have hb (v : NNReal) : BddAbove ((fun z => X z w) '' Icc 0 v) := by
        obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
          (fun z => X z w) (fun z => (hx z).1) (fun z => by
            rcases (hx z).2 with h | h
            · subst z
              exact ⟨X 0 w,by simp⟩
            · exact h) v
        exact ⟨b,fun y ⟨z,hz,hy⟩ => hy ▸ hb ⟨⟨z,hz⟩,rfl⟩⟩
      have hcontact := WorkerC.continuousInverseContact X C w
        (fun z => (hx z).1) hb hw.2.1 hw.2.2.2 r u hT hlev
      rw [← hu]
      right
      rw [WithTop.untopD_coe]
      exact hcontact
  refine ⟨fun w => V (r,w),hStop r,?_,?_⟩
  · exact hEq
  · rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hContact] with w hw
    apply propext
    change (V (r,w) ≠ ⊤ ∧ X ((V (r,w)).untopD 0) w ≠
      runningMaximum X ((V (r,w)).untopD 0) w) ↔ False
    rcases hw with htop | hc
    · simp [htop]
    · exact iff_false_intro (fun h => h.2 hc)
