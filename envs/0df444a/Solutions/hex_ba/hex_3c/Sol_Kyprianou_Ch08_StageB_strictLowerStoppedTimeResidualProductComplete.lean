-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strictLowerStoppedTimeResidualProductComplete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:42:04.843984+00:00
-- url     : https://prove2.me/submissions/9a3f8ab8-d139-49ed-9ee4-4ea76117aaf8

import Theorems.hex_a6.hex_ee.Thm_Kyprianou_Ch08_StageB_strictLowerStoppedTimeDeficitProductComplete
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open Filter MeasureTheory ProbabilityTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- At a finite strict lower passage on a complete space, the actual
    passage time and deficit relative to the barrier have product law
    with the entire future increment path. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (a : ℝ) :
    let τ := tauMinus X a
    let μ := P.restrict {w | τ w ≠ ⊤}
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w+t) w-X (r w) w
    Measurable τ ∧
      μ.map (fun w => ((r w,a-X (r w) w),Y w)) =
        (μ.map (fun w => (r w,a-X (r w) w))).prod (P.map (fun w t => X t w)) := by
  classical
  intro τ μ r Y
  obtain ⟨hτ,hLaw⟩ := strictLowerStoppedTimeDeficitProductComplete P X hX hJ hR a
  let H : Ω → ℝ≥0 × ℝ := fun w => (r w,-X (r w) w)
  let K : ℝ≥0 × ℝ → ℝ≥0 × ℝ := fun z => (z.1,a+z.2)
  let R : Ω → (ℝ≥0 → ℝ) := fun w t => X t w
  let ρ := P.map R
  have hK : Measurable K := measurable_fst.prodMk (measurable_const.add measurable_snd)
  have hr : Measurable r := hτ.untopD 0
  have hJr : Measurable (fun w => X (r w) w) := hJ.comp (hr.prodMk measurable_id)
  have hH : Measurable H := hr.prodMk hJr.neg
  have hR' : Measurable R := measurable_pi_lambda _ fun t =>
    hJ.comp (measurable_const.prodMk measurable_id)
  have hY : Measurable Y := measurable_pi_lambda _ fun t =>
    (hJ.comp ((hr.add_const t).prodMk measurable_id)).sub hJr
  haveI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (P.restrict {w | τ w ≠ ⊤}))
  haveI : IsFiniteMeasure (μ.map H) := Measure.isFiniteMeasure_map μ H
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hR'.aemeasurable
  have hp := congrArg (Measure.map (Prod.map K (id : (ℝ≥0 → ℝ) → _))) hLaw
  change Measure.map (Prod.map K id) (μ.map (fun w => (H w,Y w))) =
      Measure.map (Prod.map K id) ((μ.map H).prod ρ) at hp
  rw [Measure.map_map (hK.prodMap measurable_id) (hH.prodMk hY),
    ← Measure.map_prod_map _ _ hK measurable_id, Measure.map_id,
    Measure.map_map hK hH] at hp
  exact ⟨hτ,by simpa only [K,H,Function.comp_def,Prod.map_apply,id_eq,sub_eq_add_neg] using hp⟩
