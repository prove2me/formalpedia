-- Prove2me | solution 1 for actualAdmissibleClockHasGenuineStoppedBivariateCompanionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:47:14.143864+00:00
-- url     : https://prove2.me/submissions/24345d3d-e0b5-480c-8dee-d3e333cf860c

import Theorems.hex_c5.hex_21.Thm_actualAdmissibleLadderHasIndependentLifetimeModelOnCompletionV1
import Theorems.hex_60.hex_d2.Thm_realLevyProcessPullsBackAlongMeasurePreservingV1
import Theorems.hex_ab.hex_1f.Thm_admissibleLocalTimePreservedByMeasureCompletionV1
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_dc.hex_f2.Thm_exactActualStoppedLadderModelHasGenuineJointTripletV1
import Theorems.hex_64.hex_02.Thm_Kyprianou_Ch05_bivariateLevyMeasureSigmaFiniteV1
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1

open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal Topology ENNReal Classical
set_option autoImplicit false

private theorem actualStoppedLadderClockUsesExactExtendedInverseV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) :
    let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let U (s : NNReal) (w : Ω) := (inverseLocalTime L s w).untopD 0
    let height (s : NNReal) (w : Ω) := (runningMaximum X (U s w) w).toNNReal
    let A (w : Ω) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then (inverseLocalTime L s w,height s w) else (⊤,⊤)
    let B (w : Ω) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then ((U s w:WithTop NNReal),height s w) else (⊤,⊤)
    A = B := by
  dsimp only
  funext w s
  let D := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
  by_cases hs : (s:WithTop NNReal) < D
  · have hfin := ((Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 s).mp hs
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hfin
    simp only [show (s:WithTop NNReal) < sSup ((fun t : NNReal =>
      (L t w:WithTop NNReal)) '' univ) from hs,if_true,← hu,WithTop.untopD_coe]
  · have hn : ¬ (s:WithTop NNReal) < sSup ((fun t : NNReal =>
      (L t w:WithTop NNReal)) '' univ) := hs
    simp only [if_neg hn]

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal) (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    let Ωc := NullMeasurableSpace Ω P
    let Xc (t : NNReal) (w : Ωc) := X t w
    let Fc (t : NNReal) : MeasurableSpace Ωc := F t
    let Lc (t : NNReal) (w : Ωc) := L t w
    let D (w : Ωc) := sSup ((fun t : NNReal => (Lc t w:WithTop NNReal)) '' univ)
    let A (w : Ωc) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then (inverseLocalTime Lc s w,
        (runningMaximum Xc ((inverseLocalTime Lc s w).untopD 0) w).toNNReal) else (⊤,⊤)
    IsRealLevyProcess P.completion Xc ∧ IsAdmissibleLocalTimeAtMaximum P.completion Fc Xc Lc ∧
      Measurable D ∧ Measurable A ∧
      ∃ (Γ : Type) (mΓ : MeasurableSpace Γ),
        letI : MeasurableSpace Γ := mΓ
        ∃ (Q : Measure Γ) (Z : NNReal → Γ → NNReal × NNReal)
            (E : Γ → WithTop NNReal) (η dT dH : ℝ) (ν : Measure (ℝ × ℝ))
            (hQ : IsProbabilityMeasure Q),
          letI : IsProbabilityMeasure Q := hQ
          let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
            if (s:WithTop NNReal) < E w then
              (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal)) else (⊤,⊤)
          IsBivariateSubordinator Q Z ∧
          (∀ w, Z 0 w = (0,0)) ∧ Measurable E ∧ Measurable B ∧ 0 ≤ η ∧
          IndepFun E (fun w s => Z s w) Q ∧
          (∀ t : NNReal, Q {w | (t:WithTop NNReal) < E w} =
            ENNReal.ofReal (Real.exp (-η*(t:ℝ)))) ∧
          Measure.map (fun w => (D w,A w)) P.completion = Measure.map (fun w => (E w,B w)) Q ∧
          Measure.map A P.completion = Measure.map B Q ∧
          ν {(0,0)} = 0 ∧ SigmaFinite ν ∧
          Kyprianou.Ch05.IsKilledBivariateSubordinator Q
            (fun t w => ((Z t w).1:ℝ)) (fun t w => ((Z t w).2:ℝ)) E η dT dH ν := by
  classical
  dsimp only
  let Ωc := NullMeasurableSpace Ω P
  let R := P.completion
  letI : IsProbabilityMeasure R := ⟨measure_univ (μ := P)⟩
  let Xc (t : NNReal) (w : Ωc) := X t w
  let Fc (t : NNReal) : MeasurableSpace Ωc := F t
  let Lc (t : NNReal) (w : Ωc) := L t w
  let p : Ωc → Ω := fun w => w
  have hp : Measurable p := fun V hV => hV.nullMeasurableSet
  have hm : Measure.map p R = P := by
    ext V hV
    rw [Measure.map_apply hp hV]
    exact P.completion_apply V
  have hXc : IsRealLevyProcess R Xc :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P R p ⟨hp,hm⟩ X hX
  have hLc : IsAdmissibleLocalTimeAtMaximum R Fc Xc Lc :=
    admissibleLocalTimePreservedByMeasureCompletionV1 P F X L hL
  obtain ⟨hD,hA,Γ,mΓ,Q,Z,E,η,hQ,hZ,hZ0,hE,hη,hη0,hInd,hS,hJoint⟩ :=
    actualAdmissibleLadderHasIndependentLifetimeModelOnCompletionV1 P F X L hX hL
  letI : MeasurableSpace Γ := mΓ
  letI : IsProbabilityMeasure Q := hQ
  let D (w : Ωc) := sSup ((fun t : NNReal => (Lc t w:WithTop NNReal)) '' univ)
  let A' (w : Ωc) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < D w then
      ((((inverseLocalTime Lc s w).untopD 0:NNReal):WithTop NNReal),
        (runningMaximum Xc ((inverseLocalTime Lc s w).untopD 0) w).toNNReal) else (⊤,⊤)
  let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < E w then
      (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal)) else (⊤,⊤)
  change Measurable D at hD
  change Measurable A' at hA
  change R.map (fun w => (D w,A' w)) = Q.map (fun w => (E w,B w)) at hJoint
  have hB : Measurable B := by
    apply measurable_pi_lambda
    intro t
    exact Measurable.ite (hE measurableSet_Ioi)
      ((WithTop.measurable_coe.comp (hZ.1 t).fst).prodMk
        (WithTop.measurable_coe.comp (hZ.1 t).snd)) measurable_const
  have hMarg : R.map A' = Q.map B := by
    have e := congrArg (Measure.map Prod.snd) hJoint
    rw [Measure.map_map measurable_snd (hD.prodMk hA),
      Measure.map_map measurable_snd (hE.prodMk hB)] at e
    exact e
  have hM := (realLevyRunningMaximumPathwiseControlsV1 R Xc hXc).mono (fun _ hw => hw.2.2.2.1)
  obtain ⟨κ,hκ,hCont,_⟩ :=
    actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 R Fc Xc Lc hXc hLc
  obtain ⟨dT,dH,ν,h0,hTriplet⟩ :=
    exactActualStoppedLadderModelHasGenuineJointTripletV1 R Q Xc Lc Z E hM
      hZ hZ0 hE η hη hη0 hInd hS κ hCont hκ hA hMarg
  have hTripletDetails := hTriplet
  obtain ⟨_,_,_,_,_,_,_,_,_,hs,hi,_⟩ := hTripletDetails
  let hSigma := Kyprianou.Ch05.bivariateLevyMeasureSigmaFiniteV1 ν hs h0 hi
  let A (w : Ωc) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < D w then
      (inverseLocalTime Lc s w,(runningMaximum Xc ((inverseLocalTime Lc s w).untopD 0) w).toNNReal)
    else (⊤,⊤)
  have hCast : A = A' := actualStoppedLadderClockUsesExactExtendedInverseV1 Xc Lc
  refine ⟨hXc,hLc,hD,?_,Γ,mΓ,Q,Z,E,η,dT,dH,ν,hQ,hZ,hZ0,hE,hB,hη,hInd,hS,?_,?_,h0,hSigma,hTriplet⟩
  · change Measurable A
    rw [hCast]
    exact hA
  · change R.map (fun w => (D w,A w)) = Q.map (fun w => (E w,B w))
    rw [hCast]
    exact hJoint
  · change R.map A = Q.map B
    rw [hCast]
    exact hMarg
