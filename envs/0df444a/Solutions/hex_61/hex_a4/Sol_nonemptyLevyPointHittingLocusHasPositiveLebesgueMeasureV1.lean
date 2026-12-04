-- Prove2me | solution 1 for nonemptyLevyPointHittingLocusHasPositiveLebesgueMeasureV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:00:20.514508+00:00
-- url     : https://prove2.me/submissions/5f49e15b-67fd-445d-b083-295109b90d31

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_34.hex_94.Thm_normalizedRealSourceOriginAndNonzeroSamplesForcePositiveLebesgueLocusV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_f9.hex_55.Thm_positiveOriginLocusPrincipleExtendsToAnyNonpolarPointV1
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

open Kyprianou.Ch06
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X) :
    {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}}.Nonempty →
      0 < volume {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}} := by
  have positiveOriginAndNonzeroSampleTimesForcePositiveLebesgueLocusV1    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
      (u : ℕ → NNReal) (hu : ∀ n, 0 < u n) (huL : Tendsto u atTop (𝓝 0))
      (hu0 : ∀ n, ∀ᵐ w ∂P, X (u n) w ≠ 0)
      (hRet : 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = 0}) :
      0 < volume {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}} := by
    have realLevyProcessPullsBackAlongMeasurePreservingV1
        {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
        (P : Measure Omega) (Q : Measure E)
        (pi : E → Omega) (hpi : MeasurePreserving pi Q P)
        (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
        IsRealLevyProcess Q (fun t z => X t (pi z)) := by
      obtain ⟨hm,h0,hS,hI,hPath⟩ := hX
      have hae (p : Omega → Prop) (hh : ∀ᵐ w ∂P, p w) : ∀ᵐ z ∂Q, p (pi z) := by
        rw [ae_iff] at hh ⊢
        obtain ⟨N,hN,hmN,hz⟩ := exists_measurable_superset_of_null hh
        apply measure_mono_null (preimage_mono hN)
        rw [← Measure.map_apply hpi.measurable hmN,hpi.map_eq,hz]
      have hme (B : Set Omega) (hB : MeasurableSet B) : Q (pi ⁻¹' B) = P B := by
        rw [← Measure.map_apply hpi.measurable hB,hpi.map_eq]
      refine ⟨fun t => (hm t).comp hpi.measurable,hae _ h0,?_,?_,hae _ hPath⟩
      · intro s t
        have hDelta : Measurable (fun w => X (s+t) w - X s w) := (hm _).sub (hm _)
        change Measure.map ((fun w => X (s+t) w - X s w) ∘ pi) Q =
          Measure.map (X t ∘ pi) Q
        rw [← Measure.map_map hDelta hpi.measurable,← Measure.map_map (hm t) hpi.measurable,hpi.map_eq]
        exact hS s t
      · intro n times htimes A hA
        let D (i : Fin n) (w : Omega) := X (times i.succ) w-X (times i.castSucc) w
        have hD (i : Fin n) : Measurable (D i) := (hm _).sub (hm _)
        have hAll : MeasurableSet {w | ∀ i : Fin n, D i w ∈ A i} := by
          rw [show {w | ∀ i : Fin n, D i w ∈ A i} = ⋂ i : Fin n, (D i) ⁻¹' A i from by ext w; simp]
          exact MeasurableSet.iInter fun i => hD i (hA i)
        change Q (pi ⁻¹' {w | ∀ i : Fin n, D i w ∈ A i}) =
          ∏ i : Fin n, Q (pi ⁻¹' (D i ⁻¹' A i))
        rw [hme _ hAll]
        simp_rw [hme _ (hD _ (hA _))]
        exact hI n times htimes A hA

    have unitExponentialObservationLawV1
        {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
        ∃ (M : Measure ℝ) (_ : IsProbabilityMeasure M),
          ∀ B : Set ℝ, MeasurableSet B → M B =
            ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1 := by
      let V : Measure ℝ := expMeasure 1
      letI : IsProbabilityMeasure V := isProbabilityMeasure_expMeasure (by norm_num)
      let Q : Measure (ℝ × Ω) := V.prod P
      obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
      let Z (tw : ℝ × Ω) := E ((fun t => X t tw.2), tw.1.toNNReal)
      have hZ : Measurable Z :=
        hE.comp (((measurable_pi_lambda _ hX.1).comp measurable_snd).prodMk
          (measurable_real_toNNReal.comp measurable_fst))
      have hZX : ∀ᵐ w ∂P, ∀ t : ℝ, Z (t,w) = X t.toNNReal w :=
        hX.2.2.2.2.mono (fun w hw t => hEval _ (fun u => (hw u).1) _)
      let M := Q.map Z
      have hM : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map hZ.aemeasurable
      refine ⟨M,hM,?_⟩
      · intro B hB
        let g (z : ℝ × Ω) : ENNReal := (Z ⁻¹' B).indicator 1 z
        rw [Measure.map_apply hZ hB, ← lintegral_indicator_one (hZ hB)]
        change (∫⁻ z, g z ∂Q) = _
        have hg : Measurable g := measurable_const.indicator (hZ hB)
        rw [show Q = V.prod P from rfl, lintegral_prod _ hg.aemeasurable]
        apply lintegral_congr
        intro t
        change (∫⁻ y, g (t,y) ∂P) = P ((X t.toNNReal) ⁻¹' B)
        rw [← lintegral_indicator_one ((hX.1 t.toNNReal) hB)]
        apply lintegral_congr_ae
        filter_upwards [hZX] with w hw
        by_cases hx : X t.toNNReal w ∈ B
        · have hz : (t,w) ∈ Z ⁻¹' B := by simpa only [Set.mem_preimage,hw t] using hx
          simp only [g,Set.indicator_of_mem hz,Set.indicator_of_mem (show w ∈ X t.toNNReal ⁻¹' B from hx)]
          rfl
        · have hz : (t,w) ∉ Z ⁻¹' B := by simpa only [Set.mem_preimage,hw t] using hx
          simp only [g,Set.indicator_of_notMem hz,Set.indicator_of_notMem (show w ∉ X t.toNNReal ⁻¹' B from hx)]
    classical
    let Q := P.completion
    let Ωc := NullMeasurableSpace Ω P
    letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
    let pi : Ωc → Ω := fun w => w
    have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
    have hmap : Measure.map pi Q = P := by
      ext A hA
      rw [Measure.map_apply hpi hA]
      rfl
    let Xc : NNReal → Ωc → ℝ := fun t w => X t w
    have hXc : IsRealLevyProcess Q Xc :=
      realLevyProcessPullsBackAlongMeasurePreservingV1 P Q pi ⟨hpi,hmap⟩ X hX
    let Y (t : NNReal) (w : Ωc) := if t = 0 then 0 else Xc t w
    have hLev : IsLevyProcess Y Q := Kyprianou.Ch06.Bridges.realLevySourceToPublished Q Xc hXc
    obtain ⟨F,hF,hRC,_⟩ := Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation Q Xc hXc
    have he := Kyprianou.Ch06.Bridges.genericZeroNormalisation Q Xc hXc.2.1
    have hm (t : NNReal) : Measurable (Y t) := by
      by_cases ht : t = 0 <;> simp [Y,ht,hXc.1 t]
    have hY := Kyprianou.Ch06.WorkerA.publishedLevyToChapterSixSource Q Y hLev hm
    have hu0' (n : ℕ) : ∀ᵐ w ∂Q, Y (u n) w ≠ 0 := by
      have hp : MeasurePreserving pi Q P := ⟨hpi,hmap⟩
      have hh : ∀ᵐ w ∂Q, X (u n) (pi w) ≠ 0 :=
        hp.quasiMeasurePreserving.tendsto_ae.eventually (hu0 n)
      filter_upwards [hh] with w hw
      change (if u n = 0 then 0 else Xc (u n) w) ≠ 0
      rw [if_neg (hu n).ne']
      exact hw
    have hHit (x : ℝ) : Q {w | ∃ t : NNReal, 0 < t ∧ Y t w = x} =
        P {w | ∃ t : NNReal, 0 < t ∧ X t w = x} := by
      have hset : {w : Ωc | ∃ t : NNReal, 0 < t ∧ Y t w = x} =
          {w : Ωc | ∃ t : NNReal, 0 < t ∧ Xc t w = x} := by
        ext w
        change (∃ t : NNReal, 0 < t ∧ Y t w = x) ↔ (∃ t : NNReal, 0 < t ∧ Xc t w = x)
        constructor <;> rintro ⟨t,ht,htx⟩ <;> exact ⟨t,ht,by simpa only [Y,if_neg ht.ne'] using htx⟩
      rw [hset]
      rfl
    obtain ⟨M,hMp,hM⟩ := unitExponentialObservationLawV1 P X hX
    letI : IsProbabilityMeasure M := hMp
    have hMY (B : Set ℝ) (hB : MeasurableSet B) :
        M B = ∫⁻ t : ℝ, Q {w | Y t.toNNReal w ∈ B} ∂expMeasure 1 := by
      rw [hM B hB]
      apply lintegral_congr
      intro t
      have hf : Q {w | Y t.toNNReal w ∈ B} = Q {w | Xc t.toNNReal w ∈ B} := by
        apply measure_congr
        filter_upwards [he] with w hw
        change (Y t.toNNReal w ∈ B) = (Xc t.toNNReal w ∈ B)
        exact congrArg (fun y => y ∈ B) (hw _)
      rw [hf]
      rfl
    have hPos := normalizedRealSourceOriginAndNonzeroSamplesForcePositiveLebesgueLocusV1
      Q F Y hY hLev hF hRC u hu huL hu0' M hMY (by rwa [hHit])
    have hh : {x | 0 < Q {w | ∃ t : NNReal, 0 < t ∧ Y t w = x}} =
        {x | 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}} :=
      Set.ext (fun x => by
        change (0 < Q {w | ∃ t : NNReal, 0 < t ∧ Y t w = x}) ↔
          (0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x})
        rw [hHit])
    exact hh ▸ hPos

  refine positiveOriginLocusPrincipleExtendsToAnyNonpolarPointV1 ?_ P X hX hNonCompound
  intro Λ m Q hQ Z hZ s hs hsL hs0 hret
  exact @positiveOriginAndNonzeroSampleTimesForcePositiveLebesgueLocusV1 Λ m Q hQ Z hZ s hs hsL hs0 hret
