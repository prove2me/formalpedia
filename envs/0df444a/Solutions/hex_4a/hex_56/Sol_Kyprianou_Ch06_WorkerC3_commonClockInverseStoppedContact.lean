-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.commonClockInverseStoppedContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:18:44.564128+00:00
-- url     : https://prove2.me/submissions/7bb62771-950d-44d1-8c64-c6a4d7619e7e

import Theorems.hex_89.hex_e9.Thm_Kyprianou_Ch06_WorkerC_inverseClockStopVersionWithoutCompleteness
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- The strict inverse of the sum of two continuous maximum clocks is an exact contact stopping time; regeneration of their sum is unnecessary. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L L' : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F) (hRC : IsRightContinuousFiltration F)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hL' : IsContinuousLocalTimeAtMaximum P F X L') (r : NNReal) :
    let C : NNReal → Omega → NNReal := fun t w => L t w + L' t w
    let T := inverseLocalTime C r
    IsStopTime F T ∧
      P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
        runningMaximum X ((T w).untopD 0) w} = 0 := by
  classical
  dsimp only
  let C : NNReal → Omega → NNReal := fun t w => L t w + L' t w
  let T := inverseLocalTime C r
  have hGood : ∀ᵐ w ∂P, Continuous (fun t => C t w) ∧
      Monotone (fun t => C t w) ∧ C 0 w = 0 ∧ HasLocalTimeSupportAtMaximum X C w := by
    filter_upwards [hL.2.2.1,hL'.2.2.1] with w hl hm
    refine ⟨hl.1.add hm.1,fun a b hab => add_le_add (hl.2.1 hab) (hm.2.1 hab),?_,?_⟩
    · simp [C,hl.2.2.1,hm.2.2.1]
    · obtain ⟨f,hf,hs⟩ := hl.2.2.2
      obtain ⟨g,hg,ht⟩ := hm.2.2.2
      refine ⟨f+g,?_,?_⟩
      · intro t
        simp [C,StieltjesFunction.add_apply,hf,hg]
      · simp only [hl.2.2.1,hm.2.2.1,NNReal.coe_zero,ENNReal.ofReal_zero,
          zero_smul,add_zero] at hs ht
        simp [C,hl.2.2.1,hm.2.2.1,StieltjesFunction.measure_add,
          Measure.support_add,hs,ht]
  have hAd (t : NNReal) : @Measurable Omega NNReal (F t) inferInstance (C t) :=
    (hL.2.1 t).add (hL'.2.1 t)
  obtain ⟨G,_,hStop,hExact⟩ :=
    Kyprianou.Ch06.WorkerC.inverseClockStopVersionWithoutCompleteness F hF hRC C hAd
  have he : ∀ᵐ w ∂P, G (r,w) = T w := by
    filter_upwards [hGood] with w hw
    exact hExact w hw.2.1 r
  refine ⟨?_,?_⟩
  · intro t
    let A : Set Omega := {w | T w ≤ (t : WithTop NNReal)}
    let B : Set Omega := {w | G (r,w) ≤ (t : WithTop NNReal)}
    have hB : @MeasurableSet Omega (F t) B := hStop r t
    have hnull : P {w | T w ≠ G (r,w)} = 0 := ae_iff.mp (show ∀ᵐ w ∂P, T w = G (r,w) from he.mono (fun w hw => hw.symm))
    let N : Set Omega := {w | T w ≠ G (r,w)}
    have heq : A = (B \ N) ∪ (A ∩ N) := by
      ext w
      by_cases hw : T w = G (r,w)
      · simp [A,B,N,hw]
      · simp [A,B,N,hw]
    rw [show {w | T w ≤ (t : WithTop NNReal)} = A from rfl,heq]
    exact (hB.diff (hComplete t N hnull)).union
      (hComplete t (A ∩ N) (measure_mono_null inter_subset_right hnull))
  · rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hGood,hX.2.2.2.2] with w hw hx
    apply propext
    change (T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
      runningMaximum X ((T w).untopD 0) w) ↔ False
    refine iff_false_intro ?_
    rintro ⟨hfin,hbad⟩
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hT : T w = (u : WithTop NNReal) := hu.symm
    have hb (v : NNReal) : BddAbove ((fun z => X z w) '' Icc 0 v) := by
      have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun z => X z w) (fun z => (hx z).1) (fun z => by
          rcases (hx z).2 with h | h
          · subst z
            exact ⟨X 0 w,by simp⟩
          · exact h) v
      obtain ⟨b,hb⟩ := h
      exact ⟨b,fun y ⟨v,hv,hy⟩ => hy ▸ hb ⟨⟨v,hv⟩,rfl⟩⟩
    have hlev := (Kyprianou.Ch06.WorkerC.continuousInverseRestart C w hw.2.1
      hw.1 hw.2.2.1 r u hT).1
    have hcon := Kyprianou.Ch06.WorkerC.continuousInverseContact X C w
      (fun z => (hx z).1) hb hw.2.1 hw.2.2.2 r u hT hlev
    exact hbad (by simpa only [hT,WithTop.untopD_coe] using hcon)
