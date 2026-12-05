-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actual_clock_killed_creeping_renewal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:19:29.268379+00:00
-- url     : https://prove2.me/submissions/feb2357b-bc43-4edf-8c8f-6a7fca3da3ab

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_d8.hex_70.Thm_actualLadderHeightHasGenuineKilledStoppedModelV1
import Theorems.hex_2b.hex_4b.Thm_creepingProbabilityEqualsActualKilledLadderHeightV1
import Theorems.hex_06.hex_0f.Thm_stoppedHeightLawDeterminesCreepingProbabilityV1
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_27.hex_b3.Thm_Kyprianou_Ch06_WorkerC_ladderStartsAtZeroIncludingKilling
import Theorems.hex_0c.hex_09.Thm_Kyprianou_Ch05_WorkerF_killedLeftLimitVersionExists
import Theorems.hex_8b.hex_3a.Thm_Kyprianou_Ch08_StageB_actual_stopped_height_identifies_zero_calendar_exponent
import Theorems.hex_d2.hex_47.Thm_Kyprianou_Ch05_positive_drift_killed_creeping_continuity_laplace

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal

/-- The actual killed height law gives the clock's genuine scalar triplet.
When its spatial drift is positive, it also gives exact interior contact
probabilities and their Laplace transform on the original path. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (F : ℝ≥0 → MeasurableSpace Ω) (L : ℝ≥0 → Ω → ℝ≥0)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ t (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t, Measurable[F t] (X t))
    (hI : ∀ (s : ℝ≥0) (n : ℕ) (times : Fin n → ℝ≥0) (A : Fin n → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s + times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (κ : ℝ → ℝ)
    (hClock : ∀ β : ℝ, 0 ≤ β →
      (∫ z, let t := inverseLocalTime L 1 z
        if t = ⊤ then (0 : ℝ) else Real.exp (-β * runningMaximum X (t.untopD 0) z) ∂P)
        = Real.exp (-κ β))
    (hMax : ∀ᵐ w ∂P, ∀ t, 0 ≤ runningMaximum X t w) :
    let p := creepingProbability P X (fun _ => (⊤ : WithTop ℝ≥0))
    ∃ (η d : ℝ) (Pi : Measure ℝ), IsKilledLaplaceTriplet η d Pi κ ∧
      (0 < d → ContinuousOn p (Ioi 0) ∧ Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
        ∀ β : ℝ, 0 < β →
          IntegrableOn (fun a => Real.exp (-β * a) * p a) (Ioi 0) ∧
          (∫ a in Ioi (0 : ℝ), Real.exp (-β * a) * p a ∂volume) = d / κ β) := by
  let p := creepingProbability P X (fun _ => (⊤ : WithTop ℝ≥0))
  obtain ⟨hm, Γ, mΓ, Q, hQ, G, E, η, d, Pi, K, hY, hK, hLap, hG0, hGrc, hm', hEq⟩ :=
    actualLadderHeightHasGenuineKilledStoppedModelV1 P X F L hX hL hC hA hI
  letI : MeasurableSpace Γ := mΓ
  letI : IsProbabilityMeasure Q := hQ
  let D (w : Ω) := sSup ((fun t : ℝ≥0 => (L t w : WithTop ℝ≥0)) '' univ)
  let R (t : ℝ≥0) (w : Ω) := runningMaximum X ((inverseLocalTime L t w).untopD 0) w
  let H (t : ℝ≥0) (w : Ω) := (R t w).toNNReal
  have hId := Kyprianou.Ch08.StageB.actual_stopped_height_identifies_zero_calendar_exponent
    P Q X L G E η d Pi K κ hY hK hLap hClock hMax hm hm' hEq
  have hκT : IsKilledLaplaceTriplet η d Pi κ :=
    ⟨hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1,
      fun β hβ => (hId β hβ).trans (hK.2.2.2.2 β hβ)⟩
  refine ⟨η, d, Pi, hκT, ?_⟩
  intro hd
  obtain ⟨Gl, hGl⟩ := Kyprianou.Ch05.WorkerF.killedLeftLimitVersionExists
    Q (fun t z => (G t z : ℝ)) E η hY
  obtain ⟨hc, hl, hpL⟩ := positive_drift_killed_creeping_continuity_laplace
    Q (fun t z => (G t z : ℝ)) Gl E η d Pi K hY hK hLap hGl hd
  have hH0 : ∀ᵐ w ∂P, H 0 w = 0 := by
    have h := Kyprianou.Ch06.WorkerC.ladderStartsAtZeroIncludingKilling P F X L hX hL hC hA hI
    filter_upwards [h] with w hw using congrArg Prod.snd hw
  have hHrc : ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < D w →
      ContinuousWithinAt (fun u => H u w) (Ici t) t := by
    filter_upwards [hX.2.2.2.2] with w hw
    intro t ht
    obtain ⟨r', htr', hr'D⟩ := exists_between ht
    have hr' : r' ≠ ⊤ := ne_of_lt (hr'D.trans_le le_top)
    obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hr'
    have htr : t < r := WithTop.coe_lt_coe.mp htr'
    have hrF : inverseLocalTime L r w ≠ ⊤ := by
      have hu : ∃ u : ℝ≥0, r < L u w := by
        by_contra! hn
        exact hr'D.not_ge (sSup_le (by
          rintro _ ⟨u, _, rfl⟩
          change (L u w : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)
          exact_mod_cast hn u))
      rcases hu with ⟨u, huu⟩
      have hj : (u : WithTop ℝ≥0) ∈ (fun v : ℝ≥0 => (v : WithTop ℝ≥0)) ''
          {v : ℝ≥0 | r < L v w} := ⟨u, huu, rfl⟩
      exact ne_of_lt ((sInf_le hj).trans_lt (WithTop.coe_lt_top u))
    have hcad := Kyprianou.Ch06.WorkerC.boundedLadderPathCadlag X L w r hrF hw
    have hcR : ContinuousWithinAt (fun u => H (min u r) w) (Ici t) t :=
      (continuous_snd.continuousAt.comp_continuousWithinAt (hcad.2.2 t).1)
    apply hcR.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htr)] with u hu
      rw [min_eq_left (show u < r from hu).le]
    · rw [min_eq_left htr.le]
  have hCG : ∀ a : ℝ, 0 < a →
      p a = creepingProbability Q (fun t z => (G t z : ℝ)) E a := by
    intro a ha
    have h1 := creepingProbabilityEqualsActualKilledLadderHeightV1 P X F L hX hL a ha
    have h2 := stoppedHeightLawDeterminesCreepingProbabilityV1 P Q H G D E a ha
      (hH0.mono fun w hw _ => by simp [hw, ha.le])
      (Filter.Eventually.of_forall fun w _ => by simp [hG0 w, ha.le])
      hHrc (hGrc.mono fun w hw t _ => hw t) hm hm' hEq
    have hpre : creepingProbability P R D a =
        creepingProbability P (fun t w => (H t w : ℝ)) D a := by
      apply congrArg ENNReal.toReal (measure_congr ?_)
      filter_upwards [hMax] with w hw
      have hR (t : ℝ≥0) : (H t w : ℝ) = R t w := Real.coe_toNNReal _ (hw _)
      have hTime : strictUpcrossing R D a w =
          strictUpcrossing (fun t z => (H t z : ℝ)) D a w := by simp [strictUpcrossing, hR]
      apply propext
      change (PassageFinite R D a w ∧ Kyprianou.Ch05.passageOvershoot R D a w = 0) ↔
        (PassageFinite (fun t z => (H t z : ℝ)) D a w ∧
          Kyprianou.Ch05.passageOvershoot (fun t z => (H t z : ℝ)) D a w = 0)
      simp only [PassageFinite, Kyprianou.Ch05.passageOvershoot,
        passageFiniteTime, ← hTime, hR]
    have h1' : p a = creepingProbability P R D a := by
      simpa only [p, R, D, image_univ] using h1
    exact h1'.trans (hpre.trans h2)
  have hPc : ContinuousOn p (Ioi 0) := hc.congr fun a ha => hCG a ha
  have hPl : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    hl.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun a ha => (hCG a ha).symm)
  refine ⟨hPc, hPl, ?_⟩
  intro β hβ
  obtain ⟨hInt, hLL⟩ := hpL β hβ
  have hEvent : (fun a => Real.exp (-β * a) * p a) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      (fun a => Real.exp (-β * a) * creepingProbability Q (fun t z => (G t z : ℝ)) E a) := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))] with a ha
    exact congrArg (fun r => Real.exp (-β * a) * r) (hCG a ha)
  exact ⟨hInt.congr hEvent.symm, (integral_congr_ae hEvent).trans (hLL.trans (by rw [hId β hβ.le]))⟩
