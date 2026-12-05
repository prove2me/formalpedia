-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strict_upper_germ_at_extended_stop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:34:48.463187+00:00
-- url     : https://prove2.me/submissions/bd1235f7-204d-4e4f-b7b1-cedc8ded47dd

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_e7.hex_1b.Thm_Kyprianou_Ch08_StageB_stoppedObservableAndFuturePathProduct
import Theorems.hex_46.hex_86.Thm_Kyprianou_Ch08_StageB_rawStrictUpcrossingClock
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory Set Topology Kyprianou.Ch03 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- The strict upper germ at zero transfers to any finite stopping time
    of the actual real Lévy path by the stopped whole-future product law. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hNat : IsCompletedNaturalFiltration P X F)
    (hJoint : Measurable (fun a : ℝ≥0 × Ω => X a.1 a.2))
    (hRight : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hUp : ∀ᵐ w ∂P, tauPlus X 0 w = 0)
    (T : Ω → WithTop ℝ≥0) (hT : MeasureTheory.IsStoppingTime F T) :
    ∀ᵐ w ∂P, T w ≠ ⊤ → ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0,
      0 < t ∧ t < ε ∧ X ((T w).untopD 0 + t) w > X ((T w).untopD 0) w := by
  classical
  obtain ⟨C, hC, hCeq⟩ := rawStrictUpcrossingClock
  let E : Set Ω := {w | T w ≠ ⊤}
  let r (w : Ω) := (T w).untopD 0
  let R (w : Ω) (t : ℝ≥0) := X t w
  let Y (w : Ω) (t : ℝ≥0) := X (r w+t) w - X (r w) w
  let μ := P.restrict E
  let ρ := P.map R
  let B : Set (ℝ≥0 → ℝ) := {f | C (0,f) ≠ 0}
  have hEm : MeasurableSet E := (hT.measurable' (measurableSet_singleton ⊤)).compl
  have hr : Measurable r := hT.measurable'.untopD 0
  have hR : Measurable R := measurable_pi_lambda _ fun t =>
    hJoint.comp (measurable_const.prodMk measurable_id)
  have hY : Measurable Y := measurable_pi_lambda _ fun t =>
    (hJoint.comp ((hr.add_const t).prodMk measurable_id)).sub (hJoint.comp (hr.prodMk measurable_id))
  have hB : MeasurableSet B :=
    (((hC.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton 0))).compl
  have hOrig : ρ B = 0 := by
    rw [Measure.map_apply hR hB]
    apply mem_ae_iff.mp
    filter_upwards [hUp] with w hw
    change C (0,R w) = 0
    rw [hCeq 0 (R w) (hRight w)]
    exact hw
  have hLaw := stoppedObservableAndFuturePathProduct P F X hX hNat hJoint T hT
    (fun _ : Ω => ()) measurable_const (fun s hs t => (measurable_const hs).inter (hT t))
  have hNull : μ (Y ⁻¹' B) = 0 := by
    have hMeasure := congrArg (fun m : Measure (Unit × (ℝ≥0 → ℝ)) => m (univ ×ˢ B)) hLaw
    rw [Measure.map_apply (measurable_const.prodMk hY) (MeasurableSet.univ.prod hB), Measure.prod_prod,
      hOrig, mul_zero] at hMeasure
    have he : (fun w => ((),Y w)) ⁻¹' (univ ×ˢ B) = Y ⁻¹' B := by
      ext w
      simp
    change μ ((fun w => ((),Y w)) ⁻¹' (univ ×ˢ B)) = 0 at hMeasure
    rwa [he] at hMeasure
  have hAe : ∀ᵐ w ∂μ, C (0,Y w) = 0 := by
    have hm : {w | C (0,Y w) = 0} ∈ ae μ := by
      apply mem_ae_iff.mpr
      change μ {w | ¬ C (0,Y w) = 0} = 0
      exact hNull
    exact hm
  have hFull : ∀ᵐ w ∂P, w ∈ E → C (0,Y w) = 0 := (ae_restrict_iff' hEm).mp hAe
  filter_upwards [hFull] with w hw
  intro hfin ε hε
  have hYR (t : ℝ≥0) : ContinuousWithinAt (Y w) (Ici t) t := by
    have hShift : ContinuousWithinAt (fun s => X (r w+s) w) (Ici t) t :=
      (hRight w (r w+t)).comp (continuous_const.add continuous_id).continuousWithinAt
        (fun a ha => (show r w+t ≤ r w+a from add_le_add_right (show t ≤ a from ha) _))
    exact hShift.sub continuousWithinAt_const
  have h0 := hw hfin
  rw [hCeq 0 (Y w) hYR] at h0
  have hlt : sInf {a : WithTop ℝ≥0 | ∃ t : ℝ≥0,
      0 < t ∧ (t : WithTop ℝ≥0) = a ∧ 0 < Y w t} < (ε : WithTop ℝ≥0) := by
    rw [h0, ← WithTop.coe_zero]; exact WithTop.coe_lt_coe.mpr hε
  obtain ⟨a, ⟨t, ht, rfl, hpos⟩, hte⟩ := sInf_lt_iff.mp hlt
  exact ⟨t, ht, WithTop.coe_lt_coe.mp hte, sub_pos.mp hpos⟩
