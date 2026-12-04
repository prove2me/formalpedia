-- Prove2me | solution 1 for actualScalarRenewalPotentialLaplaceFromTimeTestsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:16:10.986273+00:00
-- url     : https://prove2.me/submissions/b895773b-5a0d-4bfe-8bfb-2f891acd22fe

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
import Theorems.hex_80.hex_ba.Thm_actualLadderPotentialRealLaplaceOnAnySpaceV1
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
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

private theorem actualLadderRealExponentAndPotentialV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∃ (k : ℝ → ℝ → ℝ) (U : Measure (NNReal × ℝ)),
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ k a b) ∧
      (∀ b : ℝ, 0 ≤ b → ContinuousWithinAt (fun a => k a b) (Ici 0) 0) ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime L r w
          if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
            b*runningMaximum X (t.untopD 0) w) ∂P) = Real.exp (-(r:ℝ)*k a b)) ∧
      (∀ B : Set (NNReal × ℝ), MeasurableSet B →
        U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
          t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume) ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        (∫⁻ z, ENNReal.ofReal (Real.exp (-a*(z.1:ℝ)-b*z.2)) ∂U) = (ENNReal.ofReal (k a b))⁻¹ := by
  classical
  obtain ⟨κ,hκ,hCont,_⟩ := actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F X L hX hLocal
  let k (a b : ℝ) := (κ (↑a : ℂ) (↑b : ℂ)).re
  have hLm (t : NNReal) : Measurable (L t) := (hLocal.2.2.1 t).mono (hLocal.1.2 t) le_rfl
  have hMono := hLocal.2.2.2.1.mono (fun _ hw => hw.2.1)
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let pi : NullMeasurableSpace Omega P → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext B hB
    rw [Measure.map_apply hpi hB]
    rfl
  let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
  let L' (t : NNReal) (w : NullMeasurableSpace Omega P) := L t w
  have hX' : IsRealLevyProcess P.completion X' :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  have hLm' (t : NNReal) : Measurable (L' t) := (hLm t).comp hpi
  have hMono' : ∀ᵐ w ∂P.completion, Monotone (fun r => L' r w) := hMono
  obtain ⟨U,hU⟩ := actualBivariateLadderPotentialExistsOnCompleteSampleV1
    P.completion X' L' hX' hLm' hMono'
  have hUI (B : Set (NNReal × ℝ)) (hB : MeasurableSet B) :
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume := hU B hB
  have hReal := actualLadderPotentialRealLaplaceOnAnySpaceV1 P X L U hX hLm hMono hUI κ hκ
  refine ⟨k,U,fun a b ha hb => (hReal a b ha hb).2.1,?_,?_,hUI,?_⟩
  · intro b hb
    let f (a : ℝ) : ℂ × ℂ := ((↑a : ℂ),(↑b : ℂ))
    have hF : ContinuousWithinAt f (Ici 0) 0 :=
      (Complex.continuous_ofReal.prodMk continuous_const).continuousWithinAt
    have hMap : MapsTo f (Ici 0) {ab : ℂ × ℂ | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re} := by
      intro a ha
      exact ⟨by simpa [f] using ha,by simpa [f] using hb⟩
    have h := hCont (f 0) (hMap (mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0)))
    have h' := h.comp hF hMap
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt h'
  · intro a b ha hb r
    have hh := hκ (↑a : ℂ) (↑b : ℂ) (by simpa using ha) (by simpa using hb) r
    have hRe := (hReal a b ha hb).1
    let f (w : Omega) :=
      let t := inverseLocalTime L r w
      if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
        b*runningMaximum X (t.untopD 0) w)
    have he : (∫ w, (↑(f w) : ℂ) ∂P) =
      ∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp (-( (↑a:ℂ) * (↑((t.untopD 0 : NNReal):ℝ):ℂ) +
            (↑b:ℂ) * (↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P := by
      apply integral_congr_ae
      filter_upwards [] with w
      unfold f
      dsimp only
      split_ifs with h
      · simp
      · rw [Complex.ofReal_exp]
        push_cast
        congr 1
        ring
    rw [hh,integral_complex_ofReal,hRe] at he
    have he' : (↑(∫ w, f w ∂P) : ℂ) = ↑(Real.exp (-(r:ℝ)*k a b)) := by
      rw [Complex.ofReal_exp]
      push_cast
      exact he
    exact Complex.ofReal_injective he'
  · intro a b ha hb
    have he := (hReal a b ha hb).2.2
    let c : NNReal × ℝ → ℝ × ℝ := fun z => ((z.1:ℝ),z.2)
    have hc : Measurable c :=
      (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
    let f (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-a*z.1-b*z.2))
    have hf : Measurable f := by dsimp only [f]; fun_prop
    change (∫⁻ z, f z ∂(U.map c)) = _ at he
    rw [lintegral_map hf hc] at he
    exact he
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (φ : ℝ → ℝ)
    (hTime : ∀ t : NNReal, ∀ b : ℝ, 0 ≤ b →
      (∫ w, let u := inverseLocalTime L t w
        if u = ⊤ then 0 else Real.exp (-b*runningMaximum X (u.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*φ b))
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ s : ℝ in Ici 0,
      P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume) :
    ∀ b : ℝ, 0 ≤ b → (∫⁻ y, ENNReal.ofReal (Real.exp (-b*y)) ∂U) = (ENNReal.ofReal (φ b))⁻¹ := by
  classical
  obtain ⟨k,V,_,_,hk,hV,hLap⟩ := actualLadderRealExponentAndPotentialV1 P X F L hX hL
  have hEq : U = V.map Prod.snd := by
    ext B hB
    rw [Measure.map_apply measurable_snd hB,hU _ hB,hV _ (measurable_snd hB)]
    rfl
  intro b hb
  have hTest := hk 0 b le_rfl hb 1
  have hTest' := hTime 1 b hb
  simp only [neg_zero,zero_mul,zero_sub,neg_mul,NNReal.coe_one,one_mul] at hTest hTest'
  have hK : k 0 b = φ b := by
    have hh := Real.exp_injective (hTest.symm.trans hTest')
    linarith
  rw [hEq,lintegral_map (by fun_prop) measurable_snd]
  simpa only [neg_zero,zero_mul,zero_sub,neg_mul,hK] using hLap 0 b le_rfl hb
