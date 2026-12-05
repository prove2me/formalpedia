-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bvZeroReturnProbabilityFromStoppedDeficitRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:57:08.897466+00:00
-- url     : https://prove2.me/submissions/ac6ecc9b-577e-49f3-b562-6748afec19c6

import Theorems.hex_32.hex_ae.Thm_Kyprianou_Ch04_exercise49StoppedDeficitFutureProductV1
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

private theorem dense_strict_event (Q : Set ℝ≥0) (hQ : Dense Q)
    (f : ℝ≥0 → ℝ) (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (a : ℝ) :
    (∃ t : ℝ≥0, 0 < t ∧ a < f t) ↔
      ∃ t ∈ Q ∩ Ioi (0 : ℝ≥0), a < f t := by
  constructor
  · rintro ⟨t, ht, hft⟩
    have h₀ : {s : ℝ≥0 | a < f s} ∈ 𝓝[Ici t] t :=
      hRight t (Ioi_mem_nhds hft)
    have h : {s : ℝ≥0 | a < f s} ∈ 𝓝[>] t :=
      nhdsWithin_mono _ Ioi_subset_Ici_self h₀
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    obtain ⟨s, hs, hts, hsu⟩ := hQ.exists_between hu
    exact ⟨s, ⟨hs, ht.trans hts⟩, hsub ⟨hts,hsu⟩⟩
  · rintro ⟨t, ht, hft⟩
    exact ⟨t, ht.2, hft⟩

/-- Without a time discount, the actual return probability after a
    strict ruin is the exponential of the ruin deficit, averaged over
    the finite ruin event. The stopped-deficit/future-path factorization
    is used on a countably determined strict-upcrossing event. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hCadlag : ∀ w, IsCadlag (fun t => X t w))
    (hRight : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (c : ℝ)
    (hPass : ∀ a : ℝ, 0 < a →
      P {w | ∃ t : ℝ≥0, 0 < t ∧ a < X t w} = ENNReal.ofReal (Real.exp (-c * a))) :
    let τ : Ω → WithTop ℝ≥0 := fun w => sInf
      {u | ∃ t : ℝ≥0, u = (t : WithTop ℝ≥0) ∧ 0 < t ∧ X t w < 0}
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    Measurable τ →
    (∀ᵐ w ∂(P.restrict {w | τ w ≠ ⊤}), X (r w) w < 0) →
    (∀ᵐ w ∂P, (∃ t : ℝ≥0, 0 < t ∧ X t w = 0) ↔
      (τ w ≠ ⊤ ∧ ∃ u : ℝ≥0, 0 < u ∧ 0 < X (r w + u) w)) →
    P {w | ∃ t : ℝ≥0, 0 < t ∧ X t w = 0} =
      ∫⁻ w in {w | τ w ≠ ⊤}, ENNReal.ofReal (Real.exp (c * X (r w) w)) ∂P := by
  classical
  intro τ r hτ hNeg hEvent
  let E : Set Ω := {w | τ w ≠ ⊤}
  let Z : Ω → ℝ := fun w => -X (r w) w
  let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w + t) w - X (r w) w
  let Path : Ω → (ℝ≥0 → ℝ) := fun w t => X t w
  let ρ := P.map Path
  have hE : MeasurableSet E :=
    ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hτ).compl
  have hr : Measurable r := hτ.untopD 0
  have hSample : Measurable (fun w => X (r w) w) :=
    hJoint.comp (hr.prodMk measurable_id)
  have hZ : Measurable Z := hSample.neg
  have hXsect (t : ℝ≥0) : Measurable (X t) :=
    hJoint.comp (measurable_const.prodMk measurable_id)
  have hY : Measurable Y := by
    apply measurable_pi_lambda
    intro t
    exact (hJoint.comp ((hr.add_const t).prodMk measurable_id)).sub hSample
  have hPath : Measurable Path := measurable_pi_lambda _ hXsect
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hPath.aemeasurable
  have hR : ∀ w, τ w ≠ ⊤ → τ w = (r w : WithTop ℝ≥0) := by
    intro w hw
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hw
    change τ w = (((τ w).untopD 0 : ℝ≥0) : WithTop ℝ≥0)
    rw [← hu, WithTop.untopD_coe]
  have hLaw : Measure.map (fun w => (Z w, Y w)) (P.restrict E) =
      (Measure.map Z (P.restrict E)).prod ρ :=
    Kyprianou.Ch04.exercise49StoppedDeficitFutureProductV1
      P X hX hXsect hCadlag τ (fun _ => rfl) hτ r hr hR
  obtain ⟨Q, hQc, hQd⟩ := exists_countable_dense ℝ≥0
  let B : Set (ℝ × (ℝ≥0 → ℝ)) :=
    {p | ∃ t ∈ Q ∩ Ioi (0 : ℝ≥0), p.1 < p.2 t}
  have hB : MeasurableSet B := by
    have hset : B = ⋃ t ∈ Q ∩ Ioi (0 : ℝ≥0), {p : ℝ × (ℝ≥0 → ℝ) | p.1 < p.2 t} := by
      ext p
      simp [B]
    rw [hset]
    exact MeasurableSet.biUnion (hQc.mono inter_subset_left) fun t _ =>
      measurableSet_lt measurable_fst ((measurable_pi_apply t).comp measurable_snd)
  have hEvent' : (fun w => w ∈ {w | ∃ t : ℝ≥0, 0 < t ∧ X t w = 0}) =ᵐ[P]
      (fun w => w ∈ E ∩ (fun w => (Z w,Y w)) ⁻¹' B) := by
    filter_upwards [hEvent] with w hw
    apply propext
    change (∃ t : ℝ≥0, 0 < t ∧ X t w = 0) ↔ (τ w ≠ ⊤ ∧ (Z w,Y w) ∈ B)
    rw [hw]
    have hShift (t : ℝ≥0) : ContinuousWithinAt (fun s => Y w s) (Ici t) t := by
      refine ((hRight w (r w + t)).comp
        (continuous_const.add continuous_id).continuousWithinAt ?_).sub continuousWithinAt_const
      intro a ha
      exact (show r w + t ≤ r w + a from add_le_add_right (show t ≤ a from ha) _)
    have heq := dense_strict_event Q hQd (Y w) hShift (Z w)
    have hSuc (u : ℝ≥0) : Z w < Y w u ↔ 0 < X (r w + u) w := by
      change -X (r w) w < X (r w + u) w - X (r w) w ↔ _
      constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨ht, u, hu, hp⟩
      exact ⟨ht, heq.mp ⟨u, hu, (hSuc u).2 hp⟩⟩
    · rintro ⟨ht, hB⟩
      obtain ⟨u, hu, hp⟩ := heq.mpr hB
      exact ⟨ht, u, hu, (hSuc u).1 hp⟩
  have hBprob (a : ℝ) (ha : 0 < a) :
      ρ ((Prod.mk a) ⁻¹' B) = ENNReal.ofReal (Real.exp (-c * a)) := by
    have hsec : MeasurableSet ((Prod.mk a) ⁻¹' B) :=
      hB.preimage (measurable_const.prodMk measurable_id)
    change (P.map Path) ((Prod.mk a) ⁻¹' B) = _
    rw [Measure.map_apply hPath hsec, ← hPass a ha]
    congr 1
    ext w
    exact (dense_strict_event Q hQd (fun t => X t w) (hRight w) a).symm
  have hPair : Measurable (fun w => (Z w,Y w)) := hZ.prodMk hY
  have hBsec : Measurable (fun a : ℝ => ρ (Prod.mk a ⁻¹' B)) :=
    measurable_measure_prodMk_left hB
  calc
    P {w | ∃ t : ℝ≥0, 0 < t ∧ X t w = 0} =
        P (E ∩ (fun w => (Z w,Y w)) ⁻¹' B) := measure_congr hEvent'
    _ = (P.restrict E) ((fun w => (Z w,Y w)) ⁻¹' B) := by
      rw [Measure.restrict_apply (hB.preimage hPair), inter_comm]
    _ = ((P.restrict E).map (fun w => (Z w,Y w))) B := by
      rw [Measure.map_apply hPair hB]
    _ = ((Measure.map Z (P.restrict E)).prod ρ) B := by rw [hLaw]
    _ = ∫⁻ a, ρ (Prod.mk a ⁻¹' B) ∂((P.restrict E).map Z) := Measure.prod_apply hB
    _ = ∫⁻ w, ρ (Prod.mk (Z w) ⁻¹' B) ∂P.restrict E := lintegral_map hBsec hZ
    _ = ∫⁻ w, ENNReal.ofReal (Real.exp (c * X (r w) w)) ∂P.restrict E := by
      apply lintegral_congr_ae
      filter_upwards [hNeg] with w hw
      have hp : 0 < Z w := neg_pos.mpr hw
      rw [hBprob _ hp]
      congr 2
      dsimp only [Z]
      ring
