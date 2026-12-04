-- Prove2me | solution 1 for Kyprianou.Ch07.creepingImpliesPositiveAscendingDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:51:44.0182+00:00
-- url     : https://prove2.me/submissions/bb0ab010-68bc-4a57-92c4-6067d8712d2f

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
import Theorems.hex_89.hex_31.Thm_Kyprianou_Ch05_killedPotential_aliveLaplace_lintegral
import Theorems.hex_97.hex_d5.Thm_Kyprianou_Ch06_Bridges_bivariateProjectionSubordinator
import Theorems.hex_ea.hex_6a.Thm_Kyprianou_Ch06_Bridges_subordinatorToPublished
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_8f.hex_c0.Thm_Kyprianou_Ch06_WorkerC_inverseMeshRunningMaximumMeasurableVersion
import Theorems.hex_3a.hex_89.Thm_Kyprianou_Ch06_WorkerC_jointKilledCylinderMeasureExt
import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_e1.hex_ef.Thm_Kyprianou_Ch06_ascendingLadderSubordinatorDichotomyV3
import Theorems.hex_2b.hex_4b.Thm_creepingProbabilityEqualsActualKilledLadderHeightV1
import Theorems.hex_15.hex_eb.Thm_killedSubordinatorCreepingIffPositiveDriftAllActivitiesV1
import Theorems.hex_ea.hex_d1.Thm_realKilledLaplaceTripletOfNNRealHeightV1
import Theorems.hex_06.hex_0f.Thm_stoppedHeightLawDeterminesCreepingProbabilityV1
import Theorems.hex_1b.hex_8b.Thm_actualLadderExponentTransportUnderClockScaleV1
import Theorems.hex_bd.hex_73.Thm_canonicalRegularInverseLadderBivariateExponentV1
import Theorems.hex_ab.hex_1f.Thm_admissibleLocalTimePreservedByMeasureCompletionV1
import Theorems.hex_46.hex_f8.Thm_continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_c5.hex_ee.Thm_Kyprianou_Ch06_WorkerC_measurableInverseEvaluation
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Theorems.hex_0c.hex_46.Thm_Kyprianou_Ch06_closedEntranceZeroOneWithoutCompleteness
import Theorems.hex_d5.hex_d6.Thm_irregularActualCreepingLadderHeightCriterionV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

private theorem independentLifetimeFromFiniteCylinderFactorizationV1
    {Ω T S I : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → T) (Y : I → Ω → S)
    (hD : Measurable D) (hY : ∀ t, Measurable (Y t))
    (h : ∀ (k : ℕ) (times : Fin k → I) (A : Fin k → Set S) (B : Set T),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | D w ∈ B ∧ ∀ i, Y (times i) w ∈ A i} =
        P {w | D w ∈ B} * P {w | ∀ i, Y (times i) w ∈ A i}) :
    IndepFun D (fun w t => Y t w) P := by
  have hYm : Measurable (fun w t => Y t w) := measurable_pi_lambda _ hY
  apply (indepFun_iff_map_prod_eq_prod_map_map hD.aemeasurable hYm.aemeasurable).2
  haveI : IsProbabilityMeasure (P.map D) := Measure.isProbabilityMeasure_map hD.aemeasurable
  haveI : IsProbabilityMeasure (P.map (fun w t => Y t w)) := Measure.isProbabilityMeasure_map hYm.aemeasurable
  haveI : IsProbabilityMeasure (P.map (fun w => (D w,fun t => Y t w))) :=
    Measure.isProbabilityMeasure_map (hD.prodMk hYm).aemeasurable
  apply Kyprianou.Ch06.WorkerC.jointKilledCylinderMeasureExt
  intro k times A B hA hB
  let C : Set (I → S) := {f | ∀ i, f (times i) ∈ A i}
  have hc : MeasurableSet C := by
    rw [show C = ⋂ i, (fun f : I → S => f (times i)) ⁻¹' A i from by ext f; simp [C]]
    exact MeasurableSet.iInter fun i => measurable_pi_apply _ (hA i)
  change (P.map (fun w => (D w,fun t => Y t w))) (B ×ˢ C) =
    ((P.map D).prod (P.map (fun w t => Y t w))) (B ×ˢ C)
  rw [Measure.map_apply (hD.prodMk hYm) (hB.prod hc),Measure.prod_prod,
    Measure.map_apply hD hB,Measure.map_apply hYm hc]
  exact h k times A B hA hB

private theorem scalarHeightKilledTripletWithIndependentLifetimeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : NNReal → Ω → NNReal)
    (hH : IsSubordinatorProcess P (fun t w => (H t w : ℝ)))
    (hHm : ∀ t, Measurable (H t)) (hHz : ∀ᵐ w ∂P, H 0 w = 0)
    (D : Ω → WithTop NNReal) (η : ℝ) (hη : 0 ≤ η) (hD : Measurable D)
    (hTop : η = 0 → ∀ w, D w = ⊤)
    (hTail : ∀ t : NNReal, P {w | (t : WithTop NNReal) < D w} =
      ENNReal.ofReal (Real.exp (-η * (t : ℝ))))
    (hInd : IndepFun D (fun w t => H t w) P) :
    let H₀ := fun t w => if t = 0 then (0 : NNReal) else H t w
    (∀ᵐ w ∂P, ∀ t, H₀ t w = H t w) ∧
    IsKilledSubordinator P (fun t w => (H₀ t w : ℝ)) D η ∧
    ∃ (d : ℝ) (Pi : Measure ℝ) (Φ : ℝ → ℝ), IsKilledLaplaceTriplet η d Pi Φ ∧
      ∀ (t : NNReal) (q : ℝ), 0 ≤ q →
        (∫ w, Real.exp (-q * (H₀ t w : ℝ)) ∂P) = Real.exp (-(t : ℝ) * (Φ q-η)) := by
  classical
  dsimp only
  let H₀ := fun t w => if t = 0 then (0 : NNReal) else H t w
  have hae : ∀ᵐ w ∂P, ∀ t, H₀ t w = H t w := by
    filter_upwards [hHz] with w hw t
    by_cases ht : t = 0 <;> simp [H₀,ht,hw]
  have hl : Kyprianou.Ch03.IsSubordinator P (fun t w => (H₀ t w : ℝ)) := by
    convert Bridges.subordinatorToPublished P (fun t w => (H t w : ℝ)) hH using 1
    ext t w
    by_cases ht : t = 0 <;> simp [H₀,ht]
  let K (f : NNReal → NNReal) (t : NNReal) := if t = 0 then (0:ℝ) else (f t : ℝ)
  have hk : Measurable K := by
    apply measurable_pi_lambda
    intro t
    by_cases ht : t = 0
    · simp [K,ht]
    · simp only [K,ht,if_false]
      exact NNReal.continuous_coe.measurable.comp (show Measurable (fun f : NNReal → NNReal => f t) from measurable_pi_apply t)
  have hi := hInd.comp measurable_id hk
  have hind : IndepFun D (fun w t => (H₀ t w : ℝ)) P := by
    have he : K ∘ (fun w t => H t w) = (fun w t => (H₀ t w : ℝ)) := by
      funext w t
      by_cases ht : t = 0 <;> simp [K,H₀,ht]
    simpa only [Function.id_comp, he] using hi
  refine ⟨hae,⟨hl,hη,hD,hTop,hTail,hind⟩,?_⟩
  obtain ⟨d,Pi,Φ,hTrip,hLap⟩ := realKilledLaplaceTripletOfNNRealHeightV1 P H hH η hη
  refine ⟨d,Pi,Φ,hTrip,fun t q hq => ?_⟩
  rw [← hLap t q hq]
  apply integral_congr_ae
  filter_upwards [hae] with w hw
  change Real.exp (-q * (H₀ t w : ℝ)) = _
  rw [hw t]

private theorem actualLadderHeightHasGenuineKilledStoppedModelV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t : NNReal, Measurable[F t] (X t))
    (hI : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s + times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i}) :
    let D := fun w => sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ)
    let H := fun t w => (runningMaximum X ((inverseLocalTime L t w).untopD 0) w).toNNReal
    let K := fun w => (D w,fun t : NNReal => if (t : WithTop NNReal) < D w then
      (H t w : WithTop NNReal) else ⊤)
    Measurable K ∧
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ (Q : Measure Ω') (hQ : IsProbabilityMeasure Q),
        letI : IsProbabilityMeasure Q := hQ
        ∃ (G : NNReal → Ω' → NNReal) (E : Ω' → WithTop NNReal)
          (η d : ℝ) (Pi : Measure ℝ) (Φ : ℝ → ℝ),
          IsKilledSubordinator Q (fun t w => (G t w : ℝ)) E η ∧
          IsKilledLaplaceTriplet η d Pi Φ ∧
          (∀ (t : NNReal) (q : ℝ), 0 ≤ q →
            (∫ w, Real.exp (-q * (G t w : ℝ)) ∂Q) = Real.exp (-(t : ℝ) * (Φ q-η))) ∧
          (∀ w, G 0 w = 0) ∧
          (∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun u => G u w) (Ici t) t) ∧
          let K' := fun w => (E w,fun t : NNReal => if (t : WithTop NNReal) < E w then
            (G t w : WithTop NNReal) else ⊤)
          Measurable K' ∧ P.map K = Q.map K' := by
  classical
  dsimp only
  let D := fun w => sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ)
  let S := fun t w => ((inverseLocalTime L t w).untopD 0,
    (runningMaximum X ((inverseLocalTime L t w).untopD 0) w).toNNReal)
  let J := fun (w : Ω) (t : NNReal) => if (t : WithTop NNReal) < D w then
    (((S t w).1 : WithTop NNReal),((S t w).2 : WithTop NNReal))
    else (⊤,⊤)
  let K := fun w => (D w,fun t : NNReal => if (t : WithTop NNReal) < D w then
      ((S t w).2 : WithTop NNReal) else ⊤)
  let proj := fun z : WithTop NNReal × (NNReal → WithTop NNReal × WithTop NNReal) =>
    (z.1,fun t : NNReal => (z.2 t).2)
  have hp : Measurable proj := measurable_fst.prodMk
    (measurable_pi_lambda _ fun t => ((measurable_pi_apply t).comp measurable_snd).snd)
  obtain ⟨hD,hJ,hFin,hDich,hUn,hBound⟩ :=
    ascendingLadderSubordinatorDichotomyV3 P F X L hX hL hC hA hI
  have hK : Measurable K := by
    change Measurable (fun w => D w) at hD
    change Measurable J at hJ
    convert hp.comp (hD.prodMk hJ) using 1
    ext w t <;> simp only [Function.comp_apply,proj,K,J] <;> split_ifs <;> rfl
  refine ⟨hK,?_⟩
  let Out : Prop :=
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ (Q : Measure Ω') (hQ : IsProbabilityMeasure Q),
        letI : IsProbabilityMeasure Q := hQ
        ∃ (G : NNReal → Ω' → NNReal) (E : Ω' → WithTop NNReal)
          (η d : ℝ) (Pi : Measure ℝ) (Φ : ℝ → ℝ),
          IsKilledSubordinator Q (fun t w => (G t w : ℝ)) E η ∧
          IsKilledLaplaceTriplet η d Pi Φ ∧
          (∀ (t : NNReal) (q : ℝ), 0 ≤ q →
            (∫ w, Real.exp (-q * (G t w : ℝ)) ∂Q) = Real.exp (-(t : ℝ) * (Φ q-η))) ∧
          (∀ w, G 0 w = 0) ∧
          (∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun u => G u w) (Ici t) t) ∧
          let K' := fun w => (E w,fun t : NNReal => if (t : WithTop NNReal) < E w then
            (G t w : WithTop NNReal) else ⊤)
          Measurable K' ∧ P.map K = Q.map K'
  change Out
  have finish {Ω' : Type} [m' : MeasurableSpace Ω'] (Q : Measure Ω') [hQ : IsProbabilityMeasure Q]
      (B : NNReal → Ω' → NNReal × NNReal) (hB : IsBivariateSubordinator Q B)
      (E : Ω' → WithTop NNReal) (η : ℝ) (hη : 0 ≤ η) (hE : Measurable E)
      (hTop : η = 0 → ∀ w, E w = ⊤)
      (hTail : ∀ t : NNReal, Q {w | (t : WithTop NNReal) < E w} =
        ENNReal.ofReal (Real.exp (-η * (t : ℝ))))
      (hInd : IndepFun E (fun w t => B t w) Q)
      (hLaw : P.map K = Q.map (fun w => (E w, fun t : NNReal =>
        if (t : WithTop NNReal) < E w then ((B t w).2 : WithTop NNReal) else ⊤))) :
      Out := by
    let H := fun t w => (B t w).2
    have hp2 : Continuous (fun z : NNReal × NNReal => (z.2 : ℝ)) :=
      NNReal.continuous_coe.comp continuous_snd
    have hm2 : Monotone (fun z : NNReal × NNReal => (z.2 : ℝ)) :=
      fun _ _ h => NNReal.coe_le_coe.mpr h.2
    have hsub : IsSubordinatorProcess Q (fun t w => (H t w : ℝ)) := by
      apply Bridges.bivariateProjectionSubordinator Q B hB _ hp2 hm2 rfl
      intro a b hab
      exact NNReal.coe_sub hab.2
    have hHm (t : NNReal) : Measurable (H t) := (hB.1 t).snd
    have hHz : ∀ᵐ w ∂Q, H 0 w = 0 := by
      filter_upwards [hB.2.1] with w hw
      exact congrArg Prod.snd hw
    let project (f : NNReal → NNReal × NNReal) := fun t => (f t).2
    have hpj : Measurable project := measurable_pi_lambda _
      (fun t => (measurable_pi_apply t).snd)
    have hind0 : IndepFun E (fun w t => H t w) Q :=
      hInd.comp measurable_id hpj
    obtain ⟨hae,hKill,d,Pi,Φ,hTrip,hLap⟩ :=
      scalarHeightKilledTripletWithIndependentLifetimeV1 Q H hsub hHm hHz E η hη hE hTop hTail hind0
    let G := fun t w => if t = 0 then (0 : NNReal) else H t w
    have hg (t : NNReal) : Measurable (G t) := by
      by_cases ht : t = 0 <;> simp [G,ht,hHm]
    have hKg : Measurable (fun w => (E w,fun t : NNReal => if (t : WithTop NNReal) < E w then
            (G t w : WithTop NNReal) else ⊤)) :=
      hE.prodMk (measurable_pi_lambda _ fun t => Measurable.ite
        (measurableSet_lt measurable_const hE) (WithTop.measurable_coe.comp (hg t)) measurable_const)
    have hGR : ∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun u => G u w) (Ici t) t := by
      filter_upwards [hae,hB.2.2.2.2.2] with w hw hb t
      have he : (fun u => G u w) = (fun u => (B u w).2) := funext hw
      rw [he]
      exact (hb t).1.snd
    refine ⟨Ω',m',Q,hQ,G,E,η,d,Pi,Φ,hKill,hTrip,hLap,(by intro w; simp [G]),hGR,hKg,hLaw.trans ?_⟩
    apply Measure.map_congr
    filter_upwards [hae] with w hw
    congr 1
    funext t
    change (if (t : WithTop NNReal) < E w then (H t w : WithTop NNReal) else ⊤) =
      if (t : WithTop NNReal) < E w then (G t w : WithTop NNReal) else ⊤
    rw [show G t w = H t w from hw t]
  have hNoKill (hDtop : ∀ᵐ w ∂P, D w = ⊤) (hS : IsBivariateSubordinator P S) : Out := by
    apply finish P S hS (fun _ => ⊤) 0 (le_refl _) measurable_const (fun _ _ => rfl)
    · intro t
      rw [show {w : Ω | (t : WithTop NNReal) < ⊤} = univ from
        Set.eq_univ_of_forall (fun _ => WithTop.coe_lt_top _)]
      simp
    · exact indepFun_const_left _ _
    · apply Measure.map_congr
      filter_upwards [hDtop] with w hw
      simp only [K,hw,WithTop.coe_lt_top,if_true]
  rcases hDich with hd | hd
  · obtain ⟨hAll,hS⟩ := hUn hd
    apply hNoKill _ hS
    filter_upwards [hAll] with w hw
    by_contra hn
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hn
    exact (lt_irrefl ((r : NNReal) : WithTop NNReal))
      (hr.symm ▸ ((WorkerC.inverseClockSurvivalAndMonotonicity L w).2 r).2 (hw r))
  · rcases hBound hd with ⟨_,hDT,hS⟩ |
      ⟨η,hη,_,Q,hQ,hS,hQt,hRect,_,hLaw⟩
    · exact hNoKill hDT hS
    · letI := hQ
      let Path := {p : NNReal → NNReal × NNReal //
        p 0 = (0,0) ∧ Monotone (fun t => (p t).1) ∧ Monotone (fun t => (p t).2) ∧
        ∀ t, ContinuousWithinAt p (Ici t) t ∧
          (t = 0 ∨ ∃ x : NNReal × NNReal, Tendsto p (nhdsWithin t (Iio t)) (nhds x))}
      let B := fun (t : NNReal) (w : Path × NNReal) => w.1.1 t
      let E := fun (w : Path × NNReal) => (w.2 : WithTop NNReal)
      have hmE : Measurable E := WithTop.measurable_coe.comp measurable_snd
      have hi : IndepFun (fun w => w.2) (fun w t => B t w) Q :=
        independentLifetimeFromFiniteCylinderFactorizationV1 Q _ B measurable_snd hS.1 hRect
      have hi' : IndepFun E (fun w t => B t w) Q :=
        hi.comp WithTop.measurable_coe measurable_id
      let J' := fun (w : Path × NNReal) (t : NNReal) => if t < w.2 then
        (((B t w).1 : WithTop NNReal),((B t w).2 : WithTop NNReal)) else (⊤,⊤)
      have hmB : Measurable J' :=
        measurable_pi_lambda _ fun t => Measurable.ite (measurableSet_lt measurable_const measurable_snd)
          ((WithTop.measurable_coe.comp (hS.1 t).fst).prodMk
            (WithTop.measurable_coe.comp (hS.1 t).snd)) measurable_const
      refine finish Q B hS E η hη.le hmE (fun he => False.elim (hη.ne' he)) ?_ hi' ?_
      · simpa only [E,WithTop.coe_lt_coe] using hQt
      · have h := congrArg (Measure.map proj) hLaw
        change Measure.map proj (P.map (fun w => (D w,J w))) =
          Measure.map proj (Q.map (fun w => (E w,J' w))) at h
        rw [Measure.map_map hp (hD.prodMk hJ),Measure.map_map hp (hmE.prodMk hmB)] at h
        have hl : K = proj ∘ (fun w => (D w,J w)) := by
          funext w
          apply Prod.ext
          · rfl
          · funext t
            simp only [Function.comp_apply,proj,K,J]
            split_ifs <;> rfl
        have hr : (fun w => (E w,fun t : NNReal =>
            if (t : WithTop NNReal) < E w then ((B t w).2 : WithTop NNReal) else ⊤)) =
            proj ∘ (fun w => (E w,J' w)) := by
          funext w
          apply Prod.ext
          · rfl
          · funext t
            simp only [Function.comp_apply,proj,J',E,WithTop.coe_lt_coe]
            split_ifs <;> rfl
        rw [hl,hr]
        exact h

private theorem killedHeightLaplaceRateTransfersThroughStoppedPathLawV1
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (H : NNReal → Ω → NNReal) (H' : NNReal → Ω' → NNReal)
    (D : Ω → WithTop NNReal) (D' : Ω' → WithTop NNReal)
    (η d : ℝ) (Pi : Measure ℝ) (Φ κ : ℝ → ℝ)
    (hKill : IsKilledSubordinator P' (fun t w => (H' t w : ℝ)) D' η)
    (hTrip : IsKilledLaplaceTriplet η d Pi Φ)
    (hLap : ∀ (t : NNReal) (q : ℝ), 0 ≤ q →
      (∫ w, Real.exp (-q * (H' t w : ℝ)) ∂P') = Real.exp (-(t : ℝ) * (Φ q-η)))
    (hκ : ∀ q : ℝ, 0 ≤ q →
      (∫ w, if ((1 : NNReal) : WithTop NNReal) < D w then Real.exp (-q * (H 1 w : ℝ)) else 0 ∂P) =
        Real.exp (-κ q)) :
    let K := fun w => (D w,fun t : NNReal => if (t : WithTop NNReal) < D w then
      (H t w : WithTop NNReal) else ⊤)
    let K' := fun w => (D' w,fun t : NNReal => if (t : WithTop NNReal) < D' w then
      (H' t w : WithTop NNReal) else ⊤)
    Measurable K → Measurable K' → P.map K = P'.map K' →
      ∀ q : ℝ, 0 ≤ q → κ q = Φ q := by
  classical
  dsimp only
  intro hm hm' hMap q hq
  let W := WithTop NNReal × (NNReal → WithTop NNReal)
  let F (z : W) : ENNReal := if ((1 : NNReal) : WithTop NNReal) < z.1 then
    ENNReal.ofReal (Real.exp (-q * ((z.2 1).untopD 0 : NNReal))) else 0
  let f (z : W) : ℝ := if ((1 : NNReal) : WithTop NNReal) < z.1 then
    Real.exp (-q * ((z.2 1).untopD 0 : NNReal)) else 0
  have hf : Measurable f := by
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst) _ measurable_const
    apply Real.continuous_exp.measurable.comp
    exact measurable_const.mul (NNReal.continuous_coe.measurable.comp
      ((WithTop.measurable_untopD 0).comp ((measurable_pi_apply 1).comp measurable_snd)))
  have hF : Measurable F := by
    convert ENNReal.measurable_ofReal.comp hf using 1
    ext z
    change F z = ENNReal.ofReal (f z)
    unfold F f
    split_ifs <;> simp
  have hmain :
      (∫⁻ w : Ω, if ((1 : NNReal) : WithTop NNReal) < D w then ENNReal.ofReal (Real.exp (-q * (H 1 w : ℝ))) else 0 ∂P) =
      (∫⁻ w : Ω', if ((1 : NNReal) : WithTop NNReal) < D' w then ENNReal.ofReal (Real.exp (-q * (H' 1 w : ℝ))) else 0 ∂P') := by
    have ha := lintegral_map (μ := P) hF hm
    have hb := lintegral_map (μ := P') hF hm'
    rw [hMap,hb] at ha
    have hP : (∫⁻ w : Ω, if ((1 : NNReal) : WithTop NNReal) < D w then
        ENNReal.ofReal (Real.exp (-q * (H 1 w : ℝ))) else 0 ∂P) =
        ∫⁻ w : Ω, F (D w,fun t : NNReal => if (t : WithTop NNReal) < D w then
          (H t w : WithTop NNReal) else ⊤) ∂P := by
      apply lintegral_congr
      intro w
      by_cases hw : ((1 : NNReal) : WithTop NNReal) < D w <;>
        simp only [F,hw,if_true,if_false,WithTop.untopD_coe]
    have hQ : (∫⁻ w : Ω', F (D' w,fun t : NNReal => if (t : WithTop NNReal) < D' w then
          (H' t w : WithTop NNReal) else ⊤) ∂P') =
        ∫⁻ w : Ω', if ((1 : NNReal) : WithTop NNReal) < D' w then
        ENNReal.ofReal (Real.exp (-q * (H' 1 w : ℝ))) else 0 ∂P' := by
      apply lintegral_congr
      intro w
      by_cases hw : ((1 : NNReal) : WithTop NNReal) < D' w <;>
        simp only [F,hw,if_true,if_false,WithTop.untopD_coe]
    exact hP.trans (ha.symm.trans hQ)
  have hs : MeasurableSet {w : Ω' | ((1 : NNReal) : WithTop NNReal) < D' w} :=
    measurableSet_lt measurable_const hm'.fst
  obtain ⟨U,hU⟩ := canonicalKilledPotentialFamilyV1 P' (fun t w => (H' t w : ℝ)) D' η hKill
  have hCalc : (∫⁻ w : Ω', if ((1 : NNReal) : WithTop NNReal) < D' w then
      ENNReal.ofReal (Real.exp (-q * (H' 1 w : ℝ))) else 0 ∂P') =
      ENNReal.ofReal (Real.exp (-Φ q)) := by
    rw [show (fun w : Ω' => if ((1 : NNReal) : WithTop NNReal) < D' w then
        ENNReal.ofReal (Real.exp (-q * (H' 1 w : ℝ))) else 0) =
      {w : Ω' | ((1 : NNReal) : WithTop NNReal) < D' w}.indicator (fun w => ENNReal.ofReal (Real.exp (-q * (H' 1 w : ℝ)))) from by
        funext w
        simp only [Set.indicator_apply, Set.mem_ofPred_eq],
      lintegral_indicator hs]
    simpa using killedPotential_aliveLaplace_lintegral P' (fun t w => (H' t w : ℝ)) D' η d Pi Φ
      hKill hTrip hLap U hU 1 (by norm_num) q hq
  have hm0 : Measurable (fun w : Ω => if ((1 : NNReal) : WithTop NNReal) < D w then
      Real.exp (-q * (H 1 w : ℝ)) else 0) := by
    convert hf.comp hm using 1
    ext w
    by_cases hw : ((1 : NNReal) : WithTop NNReal) < D w <;>
      simp only [Function.comp_apply,f,hw,if_true,if_false,WithTop.untopD_coe]
  have hl := hκ q hq
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (by intro w; split <;> positivity)) hm0.aestronglyMeasurable] at hl
  have hv :
      (∫⁻ w : Ω, ENNReal.ofReal (if ((1 : NNReal) : WithTop NNReal) < D w then
          Real.exp (-q * (H 1 w : ℝ)) else 0) ∂P) =
      (∫⁻ w : Ω, if ((1 : NNReal) : WithTop NNReal) < D w then ENNReal.ofReal (Real.exp (-q * (H 1 w : ℝ))) else 0 ∂P) := by
    apply lintegral_congr
    intro w
    split_ifs <;> simp
  rw [hv,hmain,hCalc,ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hl
  exact neg_inj.mp (Real.exp_injective hl.symm)

private theorem finiteInverseLocalTimeHeightRightContinuousV1
    {Ω : Type} (L : NNReal → Ω → NNReal) (X : NNReal → Ω → ℝ) (w : Ω)
    (hM : ∀ t, ContinuousWithinAt (fun s => runningMaximum X s w) (Ici t) t)
    (r : NNReal) (hR : inverseLocalTime L r w ≠ ⊤) :
    ContinuousWithinAt (fun q => runningMaximum X ((inverseLocalTime L q w).untopD 0) w)
      (Ici r) r := by
  let T := fun q => inverseLocalTime L q w
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hR
  have hInvLE (q u : NNReal) (h : q < L u w) : T q ≤ (u : WithTop NNReal) :=
    sInf_le ⟨u,h,rfl⟩
  have hW (b : WithTop NNReal) (hb : T r < b) :
      ∃ u : NNReal, r < L u w ∧ (u : WithTop NNReal) < b := by
    change sInf ((fun u : NNReal => (u : WithTop NNReal)) '' {u | r < L u w}) < b at hb
    obtain ⟨_,⟨u,hu,rfl⟩,hb'⟩ := sInf_lt_iff.mp hb
    exact ⟨u,hu,hb'⟩
  obtain ⟨u,hu,_⟩ := hW ⊤ (lt_top_iff_ne_top.mpr hR)
  have hSurv : ∀ᶠ s in 𝓝[Ici r] r, T s ≠ ⊤ := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu)] with s hs
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hInvLE s u hs)
  have hLower : ∀ᶠ s in 𝓝[Ici r] r, a ≤ (T s).untopD 0 := by
    filter_upwards [hSurv, (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[Ici r] r, s ∈ Ici r)] with s hfin hs
    have hm : T r ≤ T s := sInf_le_sInf fun _ ⟨v,hv,he⟩ => ⟨v,show r < L v w from (show r ≤ s from hs).trans_lt hv,he⟩
    obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp hfin
    change (a : WithTop NNReal) = T r at ha
    rw [← ha,← hb,WithTop.coe_le_coe] at hm
    simpa only [← hb,WithTop.untopD_coe] using hm
  have hLim : Tendsto (fun s => (T s).untopD 0) (𝓝[Ici r] r) (𝓝[Ici a] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_order.2 ⟨?_,?_⟩,hLower⟩
    · intro b hb
      filter_upwards [hLower] with s hs using hb.trans_le hs
    · intro b hb
      have hb' : T r < (b : WithTop NNReal) := by
        change (a : WithTop NNReal) = T r at ha
        rw [← ha,WithTop.coe_lt_coe]
        exact hb
      obtain ⟨v,hv,hvb⟩ := hW b hb'
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hv)] with s hs
      have ht := hInvLE s v hs
      obtain ⟨c,hc⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
      rw [← hc, WithTop.untopD_coe]
      exact WithTop.coe_lt_coe.mp (lt_of_le_of_lt (hc ▸ ht) hvb)
  change (a : WithTop NNReal) = T r at ha
  change Tendsto (fun s => runningMaximum X ((T s).untopD 0) w)
    (𝓝[Ici r] r) (𝓝 (runningMaximum X ((T r).untopD 0) w))
  rw [← ha,WithTop.untopD_coe]
  have hMw : Tendsto (fun v : NNReal => runningMaximum X v w) (𝓝[Ici a] a)
      (𝓝 (runningMaximum X a w)) := hM a
  have hcom := hMw.comp hLim
  exact hcom

private theorem compatibleAdmissibleClockCreepingIffAscendingHeightDriftV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (κ : ℂ → ℂ → ℂ)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t : NNReal, Measurable[F t] (X t))
    (hI : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s + times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hκ : ∀ a b : ℂ, 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * κ a b)) :
    ∀ x : ℝ, 0 < x →
      (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) x ↔
        ∃ d : ℝ, 0 < d ∧ Tendsto (fun q : ℝ => (κ 0 (q : ℂ)).re / q) atTop (𝓝 d)) := by
  classical
  let Y (t : NNReal) (w : Ω) := runningMaximum X ((inverseLocalTime L t w).untopD 0) w
  let H (t : NNReal) (w : Ω) := (Y t w).toNNReal
  let D (w : Ω) := sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ)
  let W := WithTop NNReal × (NNReal → WithTop NNReal)
  let K (w : Ω) : W := (D w,fun t => if (t : WithTop NNReal) < D w then (H t w : WithTop NNReal) else ⊤)
  obtain ⟨hKm,Ω',m',Q,hQ,G,E,η,d,Pi,Φ,hKilled,hTrip,hLap,hZero,hRight,hK'm,hLaw⟩ :=
    actualLadderHeightHasGenuineKilledStoppedModelV1 P X F L hX hL hC hA hI
  letI : MeasurableSpace Ω' := m'
  letI : IsProbabilityMeasure Q := hQ
  let K' (w : Ω') : W := (E w,fun t => if (t : WithTop NNReal) < E w then (G t w : WithTop NNReal) else ⊤)
  change Measurable K at hKm
  change Measurable K' at hK'm
  change P.map K = Q.map K' at hLaw
  have hFin (r : NNReal) (w : Ω) : (r : WithTop NNReal) < D w ↔ inverseLocalTime L r w ≠ ⊤ := by
    constructor
    · intro hr
      obtain ⟨_,⟨u,_,rfl⟩,hu⟩ := lt_sSup_iff.mp hr
      exact ne_top_of_le_ne_top WithTop.coe_ne_top (sInf_le (show (u : WithTop NNReal) ∈
        ((fun t : NNReal => (t : WithTop NNReal)) '' {t | r < L t w}) from ⟨u,WithTop.coe_lt_coe.mp hu,rfl⟩))
    · intro h
      obtain ⟨_,⟨u,hu,rfl⟩,_⟩ := sInf_lt_iff.mp (lt_top_iff_ne_top.mpr h)
      exact (WithTop.coe_lt_coe.mpr hu).trans_le (le_sSup ⟨u,mem_univ _,rfl⟩)
  have hHY : ∀ᵐ w ∂P, ∀ t, (H t w : ℝ) = Y t w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hPath t
    let v := (inverseLocalTime L t w).untopD 0
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun r => X r w) (fun r => (hPath r).1)
      (fun r => by
        rcases (hPath r).2 with hr | hr
        · subst r; exact ⟨X 0 w,by simp⟩
        · exact hr) v
    have hB : BddAbove ((fun u => X u w) '' Icc 0 v) :=
      ⟨b,fun y ⟨u,hu,e⟩ => e ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    apply Real.coe_toNNReal
    rw [← h0]
    exact le_csSup hB ⟨0,⟨le_rfl,bot_le⟩,rfl⟩
  have hActRate (q : ℝ) (hq : 0 ≤ q) :
      (∫ w, if ((1 : NNReal) : WithTop NNReal) < D w then Real.exp (-q*(H 1 w : ℝ)) else 0 ∂P) =
      Real.exp (-(κ 0 (q:ℂ)).re) := by
    have h := actualKilledHeightComplexLawRealRay P X L (κ 0) (by
      intro t b hb
      simpa using hκ 0 b (by simp) hb t)
    apply Eq.trans _ (by simpa using (h q hq).2 1)
    apply integral_congr_ae
    filter_upwards [hHY] with w hw
    by_cases hd : ((1 : NNReal) : WithTop NNReal) < D w
    · have ht := (hFin 1 w).mp hd
      simp only [hd,if_true,ht,if_false,hw,Y,neg_mul]
    · have ht : inverseLocalTime L 1 w = ⊤ := not_not.mp (fun e => hd ((hFin 1 w).mpr e))
      simp only [hd,if_false,ht,if_true]
  have hEq := killedHeightLaplaceRateTransfersThroughStoppedPathLawV1 P Q H G D E η d Pi Φ
    (fun q => (κ 0 (q : ℂ)).re) hKilled hTrip hLap hActRate hKm hK'm hLaw
  have hlim : Tendsto (fun q : ℝ => (κ 0 (q : ℂ)).re / q) atTop (𝓝 d) := by
    apply (killedLaplaceExponentSlopeLimitV1 η d Pi Φ hTrip).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
    rw [hEq q hq]
  have hStart : ∀ᵐ w ∂P, (0 : WithTop NNReal) < D w → H 0 w = 0 := by
    let A : Set W := {z | z.2 0 ≠ 0 ∧ z.2 0 ≠ ⊤}
    have he : Measurable (fun z : W => z.2 0) := (measurable_pi_apply 0).comp measurable_snd
    have hm : MeasurableSet A := (measurableSet_eq_fun he measurable_const).compl.inter
      (measurableSet_eq_fun he measurable_const).compl
    have hn : K' ⁻¹' A = ∅ := by
      ext w
      change ((if (0 : WithTop NNReal) < E w then (G 0 w : WithTop NNReal) else ⊤) ≠ 0 ∧
        (if (0 : WithTop NNReal) < E w then (G 0 w : WithTop NNReal) else ⊤) ≠ ⊤) ↔ False
      by_cases ht : (0 : WithTop NNReal) < E w <;> simp [ht,hZero]
    have hz : P (K ⁻¹' A) = 0 := by
      rw [← Measure.map_apply hKm hm,hLaw,Measure.map_apply hK'm hm,hn,measure_empty]
    have hbad : ∀ᵐ w ∂P, w ∉ K ⁻¹' A  := by
      rw [ae_iff]
      apply measure_mono_null _ hz
      intro w hw
      exact not_not.mp hw
    filter_upwards [hbad] with w hw hD
    by_contra h
    apply hw
    change (if (0 : WithTop NNReal) < D w then (H 0 w : WithTop NNReal) else ⊤) ≠ 0 ∧
      (if (0 : WithTop NNReal) < D w then (H 0 w : WithTop NNReal) else ⊤) ≠ ⊤
    simp only [hD,if_true]
    exact ⟨fun he => h (WithTop.coe_inj.mp he),WithTop.coe_ne_top⟩
  obtain ⟨M,hMm,hM⟩ := WorkerC.inverseMeshRunningMaximumMeasurableVersion P X hX
  have hRc : ∀ᵐ w ∂P, ∀ t : NNReal, (t : WithTop NNReal) < D w →
      ContinuousWithinAt (fun u => H u w) (Ici t) t := by
    filter_upwards [hM] with w hw t ht
    exact continuous_real_toNNReal.continuousAt.comp_continuousWithinAt
      (finiteInverseLocalTimeHeightRightContinuousV1 L X w hw.2 t ((hFin t w).mp ht))
  intro x hx
  have hGeom := creepingProbabilityEqualsActualKilledLadderHeightV1 P X F L hX hL x hx
  have hGeom' : creepingProbability P X (fun _ => ⊤) x = creepingProbability P Y D x := by
    simpa only [D,Y,Set.image_univ] using hGeom
  have hh : creepingProbability P Y D x = creepingProbability P (fun t w => (H t w : ℝ)) D x := by
    unfold creepingProbability
    congr 1
    apply measure_congr
    filter_upwards [hHY] with w hw
    change (PassageFinite Y D x w ∧ passageOvershoot Y D x w = 0) =
      (PassageFinite (fun t w => (H t w : ℝ)) D x w ∧ passageOvershoot (fun t w => (H t w : ℝ)) D x w = 0)
    simp only [PassageFinite,passageOvershoot,passageFiniteTime,strictUpcrossing,hw]
  have ht := stoppedHeightLawDeterminesCreepingProbabilityV1 P Q H G D E x hx
    (hStart.mono (fun w hw hd => by rw [hw hd]; simpa using hx.le))
    (Eventually.of_forall (fun w _ => by rw [hZero w]; simpa using hx.le))
    hRc (hRight.mono (fun _ hw t _ => hw t)) hKm hK'm hLaw
  obtain ⟨ev,hem,hev⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  rw [hGeom',hh,ht,killedSubordinatorCreepingIffPositiveDriftAllActivitiesV1 Q
    (fun t w => (G t w : ℝ)) E η d Pi Φ hKilled hTrip hLap ev hem hev x hx]
  constructor
  · exact fun hd => ⟨d,hd,hlim⟩
  · rintro ⟨z,hz,hzlim⟩
    exact (tendsto_nhds_unique hzlim hlim) ▸ hz

private theorem bochnerIntegralPreservedByCompletionV1
    {Omega E : Type} [m : MeasurableSpace Omega]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (P : Measure Omega) (f : Omega → E) :
    (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫ w, f w ∂P := by
  classical
  let hle : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)) :=
    fun _ hs => hs.nullMeasurableSet
  have htrim : P.completion.trim hle = P := by
    apply @Measure.ext Omega m
    intro B hB
    exact (trim_measurableSet_eq (μ := P.completion) hle hB).trans rfl
  by_cases h : AEStronglyMeasurable f P
  · have h' : AEStronglyMeasurable f (P.completion.trim hle) :=
      (congrArg (fun Q : @Measure Omega m => AEStronglyMeasurable f Q) htrim).mpr h
    exact (integral_trim_ae hle h').trans (congrArg (fun Q : Measure Omega => ∫ w, f w ∂Q) htrim)
  · have hc : ¬ AEStronglyMeasurable (fun w : NullMeasurableSpace Omega P => f w) P.completion := by
      intro he
      have hm : Measurable (fun w : NullMeasurableSpace Omega P => f w) := by
        exact he.stronglyMeasurable_mk.measurable.congr_ae he.ae_eq_mk.symm
      have hn : NullMeasurable f P := fun B hB => hm hB
      exact h hn.aemeasurable.aestronglyMeasurable
    rw [integral_undef (fun hw => hc hw.aestronglyMeasurable),
      integral_undef (fun hw => h hw.aestronglyMeasurable)]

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
private theorem regularActualCreepingLadderHeightCriterionV1
    (hCompat : ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (κ : ℂ → ℂ → ℂ)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t : NNReal, Measurable[F t] (X t))
    (hI : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s + times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hκ : ∀ a b : ℂ, 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * κ a b)),
    ∀ x : ℝ, 0 < x →
      (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) x ↔
        ∃ d : ℝ, 0 < d ∧ Tendsto (fun q : ℝ => (κ 0 (q : ℂ)).re / q) atTop (𝓝 d)))
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (κ : ℂ → ℂ → ℂ)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hReg : IsRegularFor P X 0 (Ici 0))
    (hκ : ∀ a b : ℂ, 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * κ a b)) :
    ∀ x : ℝ, 0 < x →
      (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) x ↔
        ∃ d : ℝ, 0 < d ∧ Tendsto (fun q : ℝ => (κ 0 (q : ℂ)).re / q) atTop (𝓝 d)) := by
  classical
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let Ωc := NullMeasurableSpace Ω P
  let π : Ωc → Ω := fun w => w
  have hπ : Measurable π := fun A hA => hA.nullMeasurableSet
  have hmap : Measure.map π P.completion = P := by
    ext A hA
    rw [Measure.map_apply hπ hA]
    rfl
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  let Lc : NNReal → Ωc → NNReal := fun t w => L t w
  let Fc : NNReal → MeasurableSpace Ωc := fun t => F t
  have hXc : IsRealLevyProcess P.completion Xc :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion π ⟨hπ,hmap⟩ X hX
  have hRc : IsRegularFor P.completion Xc 0 (Ici 0) := hReg
  have hLc : IsAdmissibleLocalTimeAtMaximum P.completion Fc Xc Lc :=
    admissibleLocalTimePreservedByMeasureCompletionV1 P F X L hL
  obtain ⟨G,M,k,hNat,hM,hCM,hExp,hCont,hDiff⟩ :=
    canonicalRegularInverseLadderBivariateExponentV1 P.completion Xc hXc hRc
  have hComplete (t : NNReal) (A : Set Ωc) (hA : P.completion A = 0) :
      @MeasurableSet Ωc (G t) A := by
    obtain ⟨N,hAN,hNm,hN⟩ := exists_measurable_superset_of_null hA
    rw [hNat t]
    exact (le_sup_right : MeasurableSpace.generateFrom
      {B : Set Ωc | ∃ N : Set Ωc, MeasurableSet N ∧ P.completion N = 0 ∧ B ⊆ N} ≤ _) A
      (MeasurableSpace.measurableSet_generateFrom ⟨N,hNm,hN,hAN⟩)
  have hAdapted (t : NNReal) : @Measurable Ωc Real (G t) inferInstance (Xc t) := by
    have h := Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 P.completion
      (fun t w => if t = 0 then 0 else Xc t w) G hNat t
    by_cases ht : t = 0
    · subst t
      intro A hA
      by_cases hz : (0 : Real) ∈ A
      · have hn : P.completion (Xc 0 ⁻¹' A)ᶜ = 0 := by
          rw [← measure_empty (μ := P.completion)]
          apply measure_congr
          filter_upwards [hXc.2.1] with w hw
          apply propext
          change (¬ Xc 0 w ∈ A) ↔ False
          simp [hw,hz]
        simpa only [compl_compl] using (hComplete 0 _ hn).compl
      · apply hComplete 0
        rw [← measure_empty (μ := P.completion)]
        apply measure_congr
        filter_upwards [hXc.2.1] with w hw
        apply propext
        change Xc 0 w ∈ A ↔ False
        simp [hw,hz]
    · simpa [ht] using h
  have hIndependent := completedNaturalFiltrationFutureRectanglesV1 P.completion G Xc hXc hNat
  obtain ⟨c,hc,hScale⟩ := continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
    P.completion (fun t => G t) Fc Xc M Lc hXc hM hLc hCM (hLc.2.2.2.2.2.2.1 hRc)
  have hExp₀ (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ w, let τ := inverseLocalTime M r w
        if τ = ⊤ then (0 : ℂ)
        else Complex.exp (-a * (↑((τ.untopD 0 : NNReal):ℝ):ℂ) -
          b * (↑(runningMaximum Xc (τ.untopD 0) w):ℂ)) ∂P.completion) =
      Complex.exp (-(↑(r:ℝ):ℂ) * k a b) := by
    simpa only [neg_add_rev,neg_mul,sub_eq_add_neg,add_comm] using hExp a b ha hb r
  obtain ⟨hScaled,_,_⟩ := actualLadderExponentTransportUnderClockScaleV1
    P.completion Xc M Lc c hc hScale k hExp₀ hCont (fun a ha => hDiff a ha.le)
  have hKc (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ w, let τ := inverseLocalTime Lc r w
        if τ = ⊤ then (0 : ℂ)
        else Complex.exp (-a * (↑((τ.untopD 0 : NNReal):ℝ):ℂ) -
          b * (↑(runningMaximum Xc (τ.untopD 0) w):ℂ)) ∂P.completion) =
      Complex.exp (-(↑(r:ℝ):ℂ) * κ a b) := by
    let f (w : Ω) := let τ := inverseLocalTime L r w
      if τ = ⊤ then (0 : ℂ)
      else Complex.exp (-a * (↑((τ.untopD 0 : NNReal):ℝ):ℂ) -
        b * (↑(runningMaximum X (τ.untopD 0) w):ℂ))
    change (∫ w : Ωc, f w ∂P.completion) = _
    exact (bochnerIntegralPreservedByCompletionV1 P f).trans (hκ a b ha hb r)
  have hscaleReal (q : ℝ) (hq : 0 ≤ q) :
      (κ 0 (q : ℂ)).re = (k 0 (q : ℂ)).re / (c : ℝ) := by
    have he : κ 0 (q : ℂ) = k 0 (q : ℂ) / (↑(c:ℝ):ℂ) := by
      apply complexExponentialSemigroupParameterUniqueV1
      intro t ht
      have hco : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
      have ha : 0 ≤ (0:ℂ).re := by simp
      have hb : 0 ≤ ((q:ℂ)).re := by simpa
      have h := (hKc 0 (q:ℂ) ha hb t.toNNReal).symm.trans (hScaled 0 (q:ℂ) ha hb t.toNNReal)
      simpa only [hco] using h
    rw [he,Complex.div_ofReal_re]
  intro x hx
  have hComp := hCompat P.completion Xc
    (fun t => G t) M k hXc hM hComplete hAdapted hIndependent hExp₀ x hx
  change (0 < creepingProbability P X (fun _ => ⊤) x ↔ _) at hComp
  rw [hComp]
  have hs : (fun q : ℝ => (κ 0 (q : ℂ)).re / q) =ᶠ[atTop]
      (fun q : ℝ => ((k 0 (q : ℂ)).re / q) / (c : ℝ)) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
    rw [hscaleReal q hq,div_right_comm]
  have hc' : 0 < (c:ℝ) := NNReal.coe_pos.mpr hc
  constructor
  · rintro ⟨d,hd,hl⟩
    exact ⟨d/(c:ℝ),div_pos hd hc', (hl.div_const _).congr' hs.symm⟩
  · rintro ⟨d,hd,hl⟩
    refine ⟨d*(c:ℝ),mul_pos hd hc',?_⟩
    have hmul := ((hl.congr' hs).mul_const (c:ℝ))
    simpa only [div_mul_cancel₀ _ hc'.ne'] using hmul

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (kappa : Complex → Complex → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hL : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X L)
    (hKappa : ∀ (a b : Complex),
      0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime L t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
            b * (↑(Kyprianou.Ch06.runningMaximum X
                (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) * kappa a b)) :
    ∀ x : Real, 0 < x →
      0 < Kyprianou.Ch05.creepingProbability
        P X (fun _ => (⊤ : WithTop NNReal)) x →
        ∃ d : Real, 0 < d ∧
          Tendsto (fun beta : Real =>
            (kappa 0 (beta : Complex)).re / beta)
            atTop (nhds d) := by
  intro x hx
  rcases closedEntranceZeroOneWithoutCompleteness P X hX with hRegular | hIrregular
  · exact (regularActualCreepingLadderHeightCriterionV1 (@compatibleAdmissibleClockCreepingIffAscendingHeightDriftV1) P X F L kappa hX hL hRegular hKappa x hx).mp
  · exact (irregularActualCreepingLadderHeightCriterionV1 P X F L kappa hX hL hIrregular hKappa x hx).mp
