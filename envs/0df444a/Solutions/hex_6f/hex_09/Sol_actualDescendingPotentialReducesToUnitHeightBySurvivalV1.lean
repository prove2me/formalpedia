-- Prove2me | solution 1 for actualDescendingPotentialReducesToUnitHeightBySurvivalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:57:02.529166+00:00
-- url     : https://prove2.me/submissions/5053841e-f887-4c82-9dd0-13976c7f7d6b

import Theorems.hex_fa.hex_ad.Thm_actualBivariateLadderKernelMeasurableV1
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false
private theorem realLevyProcessPullsBackAlongMeasurePreservingV1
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

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (nu : Measure ℝ) [SigmaFinite nu] (U : Measure (NNReal × ℝ))
    (hU : ∀ B : Set (NNReal × ℝ), MeasurableSet B → U B = ∫⁻ s : ℝ in Ici 0,
      P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume)
    (hUnit : ∀ᵐ w ∂P, ∀ s : NNReal, let t := inverseLocalTime L s w
      t ≠ ⊤ → runningMaximum X (t.untopD 0) w = (s:ℝ))
    (At : Set NNReal) (Ah : Set ℝ) (ht : MeasurableSet At) (hh : MeasurableSet Ah) :
    (∫⁻ p : NNReal × ℝ in {p | p.1 ∈ At ∧ 0 ≤ p.2},
      nu {z : ℝ | z-p.2 ∈ Ah} ∂U) =
    ∫⁻ s : ℝ in Ici 0,
      P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ t.untopD 0 ∈ At} * nu {z : ℝ | z-s ∈ Ah} ∂volume := by
  classical
  let M := (volume : Measure ℝ).restrict (Ici 0)
  let Q := P.completion
  letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
  let e : NullMeasurableSpace Ω P → Ω := id
  have he : Measurable e := fun _ h => h.nullMeasurableSet
  have heMap : Measure.map e Q = P := by
    ext B hB
    rw [Measure.map_apply he hB]
    rfl
  let Y (t : NNReal) (w : NullMeasurableSpace Ω P) := X t (e w)
  let J (t : NNReal) (w : NullMeasurableSpace Ω P) := L t (e w)
  have hY := realLevyProcessPullsBackAlongMeasurePreservingV1 P Q e ⟨he,heMap⟩ X hX
  have hJ (t : NNReal) : Measurable (J t) :=
    ((hL.2.2.1 t).mono (hL.1.2 t) le_rfl).comp he
  have hMon : ∀ᵐ w ∂Q, Monotone (fun r => J r w) := hL.2.2.2.1.mono (fun _ hw => hw.2.1)
  obtain ⟨I,H,K,hI,hH,hK,_,_,hKL⟩ :=
    actualBivariateLadderKernelMeasurableV1 Q Y J hY hJ hMon
  have hOrig (r : ℝ) (C : Set (ℝ × ℝ)) (hC : MeasurableSet C) :
      K r C = P {w | let t := inverseLocalTime L r.toNNReal w
        t ≠ ⊤ ∧ (((t.untopD 0 : NNReal) : ℝ),runningMaximum X (t.untopD 0) w) ∈ C} := by
    rw [hKL r C hC]
    exact P.completion_apply _
  let f (z : ℝ × ℝ) : NNReal × ℝ := (z.1.toNNReal,z.2)
  have hf : Measurable f := (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
  have hUB : U = (M.bind K).map f := by
    ext B hB
    rw [hU _ hB, Measure.map_apply hf hB,Measure.bind_apply (hB.preimage hf) hK.aemeasurable]
    apply lintegral_congr
    intro s
    rw [hOrig s _ (hB.preimage hf)]
    congr 1
    ext w
    simp [f]
  let B : Set (NNReal × ℝ) := {p | p.1 ∈ At ∧ 0 ≤ p.2}
  let G (y : ℝ) := nu {z : ℝ | z-y ∈ Ah}
  have hG : Measurable G := by
    let W : Set (ℝ × ℝ) := {p | p.2-p.1 ∈ Ah}
    have hm : MeasurableSet W := (measurable_snd.sub measurable_fst) hh
    exact measurable_measure_prodMk_left hm
  have hB : MeasurableSet B :=
    (ht.preimage measurable_fst).inter (measurableSet_le measurable_const measurable_snd)
  let g := B.indicator (fun p => G p.2)
  have hg : Measurable g := (hG.comp measurable_snd).indicator hB
  change (∫⁻ p in B, G p.2 ∂U) = _
  rw [← lintegral_indicator hB,hUB,lintegral_map hg hf]
  change (∫⁻ z : ℝ × ℝ, (g ∘ f) z ∂M.bind K) = _
  rw [Measure.lintegral_bind hK.aemeasurable (hg.comp hf).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with s hs
  have hs0 : 0 ≤ s := hs
  let A : Set (ℝ × ℝ) := {z | z.1.toNNReal ∈ At}
  have hA : MeasurableSet A := ht.preimage (continuous_real_toNNReal.measurable.comp measurable_fst)
  have hKSupp : ∀ᵐ z ∂K s, z.2 = s := by
    have hN : MeasurableSet {z : ℝ × ℝ | ¬z.2 = s} :=
      (measurableSet_eq_fun measurable_snd measurable_const).compl
    rw [ae_iff,hOrig s _ hN]
    apply measure_mono_null ?_ (ae_iff.mp hUnit)
    intro w hw hu
    exact hw.2 ((hu s.toNNReal hw.1).trans (Real.coe_toNNReal _ hs0))
  have hEq : g ∘ f =ᵐ[K s] A.indicator (fun _ => G s) := by
    filter_upwards [hKSupp] with z hz
    by_cases h : z.1.toNNReal ∈ At <;> simp [g,B,f,A,h,hz,hs0]
  rw [lintegral_congr_ae hEq,lintegral_indicator hA,lintegral_const,Measure.restrict_apply_univ,
    hOrig s A hA]
  simp [A,G,mul_comm]
