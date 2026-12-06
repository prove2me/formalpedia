-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.sourceActualRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:55:52.615347+00:00
-- url     : https://prove2.me/submissions/e5065212-a5fd-4506-853c-7b404305b304

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_9b.hex_d1.Thm_Kyprianou_Ch09_McKean_sourceStoppedStateJointLaw
import Theorems.hex_9f.hex_ef.Thm_Kyprianou_Ch09_McKean_actualHorizonPushforward
import Theorems.hex_e0.hex_59.Thm_Kyprianou_Ch09_McKean_jointRestartKernel
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Actual source Lévy restart at any admissible extended stop, evaluated
in the genuine horizon law. On inherited surviving samples, the remaining
path and horizon are fresh; the right-hand law integrates over the actual
original process and clock law independently. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : SourceModel P X F)
    (e : E → WithTop ℝ≥0) (q : ℝ) (he : AEMeasurable e ν)
    (hE : ExponentialHorizon ν q e)
    (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ)
    (H : ((ℝ≥0 × ℝ) × (ℝ≥0 → ℝ)) × WithTop ℝ≥0 → ℝ≥0∞)
    (hH : Measurable H) :
    let T := fun ω => (τ ω).untopD (0 : ℝ≥0)
    let U := fun ω => (T ω, X (T ω) ω)
    let Z := fun ω u => X (T ω + u) ω - X (T ω) ω
    let P' := P.restrict {ω | τ ω ≠ ⊤}
    let M := ν.map e
    let B := {p : Ω × WithTop ℝ≥0 | (T p.1 : WithTop ℝ≥0) < p.2}
    (∫⁻ p, B.indicator (fun r => H ((U r.1,Z r.1),
      r.2 - (T r.1 : WithTop ℝ≥0))) p ∂(P'.prod M)) =
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-q*(T ω : ℝ))) *
      (∫⁻ r : Ω × WithTop ℝ≥0, H ((U ω, fun s => X s r.1), r.2) ∂(P.prod M)) ∂P' := by
  intro T U Z P' M B
  obtain ⟨hτm, hU, hZ, hLaw⟩ := Kyprianou.Ch09.McKean.sourceStoppedStateJointLaw
    P F X hX τ hτ
  obtain ⟨hMprob, hM⟩ := Kyprianou.Ch09.McKean.actualHorizonPushforward ν q e he hE
  haveI : IsProbabilityMeasure M := hMprob
  let Y := fun ω t => X t ω
  have hYm : Measurable Y := by
    apply measurable_pi_lambda
    intro t
    have hXt : Measurable[F t] (X t) := by
      apply Measurable.of_comap_le
      rw [hX.2.1 t]
      apply le_sup_of_le_left
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
    exact hXt.mono (F.le t) le_rfl
  haveI : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hYm.aemeasurable
  have h := Kyprianou.Ch09.McKean.jointRestartKernel
    P' (P.map Y) M q hM U Z hU hZ hLaw Prod.fst measurable_fst H hH
  change (∫⁻ p, B.indicator (fun r => H ((U r.1,Z r.1),
      r.2 - (T r.1 : WithTop ℝ≥0))) p ∂(P'.prod M)) =
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-q*(T ω : ℝ))) *
      (∫⁻ z, ∫⁻ r, H ((U ω,z),r) ∂M ∂(P.map Y)) ∂P' at h
  rw [h]
  apply lintegral_congr
  intro ω
  congr 1
  let K := fun p : (ℝ≥0 → ℝ) × WithTop ℝ≥0 => H ((U ω,p.1),p.2)
  have hK : Measurable K := hH.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  change (∫⁻ z, ∫⁻ r, K (z,r) ∂M ∂(P.map Y)) =
    ∫⁻ p, K (Y p.1,p.2) ∂(P.prod M)
  have hMap : (P.map Y).prod M = (P.prod M).map (Prod.map Y id) := by
    simpa only [Measure.map_id] using (Measure.map_prod_map P M hYm measurable_id)
  rw [← lintegral_prod _ hK.aemeasurable, hMap, lintegral_map hK (hYm.prodMap measurable_id)]
  rfl
