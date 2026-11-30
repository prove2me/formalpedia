-- Prove2me | solution 1 for Kyprianou.Ch05.levyDiscountedHitSupermultiplicativeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:55:35.484774+00:00
-- url     : https://prove2.me/submissions/3fff5cc0-7350-46aa-b54d-0d901dfad3e5

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_77.hex_d4.Thm_Kyprianou_Ch03_entranceAndHittingAreStoppingTimes
import Theorems.hex_e8.hex_23.Thm_Kyprianou_Ch05_discountedHitPayoffInfV1
import Theorems.hex_c4.hex_f6.Thm_Kyprianou_Ch05_levyDiscountedHitAfterStopIntegralV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- First hit x, then hit x+y strictly after that time. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    : ∀ x y, H x * H y ≤ H (x + y) := by
  have hMarkov (τ : Ω → WithTop ℝ≥0) (ht : IsStoppingTime F τ) (z : ℝ) :=
    Kyprianou.Ch05.levyDiscountedHitAfterStopIntegralV1 P F X hX hF τ ht z
  intro x y
  let τ := Kyprianou.Ch03.firstHittingTime X {x}
  let e := Kyprianou.Ch03.firstEntranceTime X {x}
  let s := fun w => (τ w).untopD 0
  let B : Set Ω := {w | τ w ≠ ⊤}
  have hc (v : WithTop ℝ≥0) (hv : v ≠ ⊤) : v = ((v.untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
    induction v using WithTop.recTopCoe with
    | top => exact (hv rfl).elim
    | coe t => rfl
  obtain ⟨_, ht, hv⟩ := Kyprianou.Ch03.entranceAndHittingAreStoppingTimes
    P F X hX hF {x} (Or.inr isClosed_singleton)
    (fun w => (e w).untopD 0) s (fun w hw => hc (e w) (by simpa [e] using hw))
    (fun w hw => hc (τ w) (by simpa [τ] using hw))
  have hB : MeasurableSet B := ht.measurableSet_eq_top.compl
  let D : Ω → ℝ≥0∞ := fun w => ENNReal.ofReal (Real.exp (-(s w : ℝ)))
  have hD : Measurable D := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp
      (measurable_neg.comp (measurable_coe_nnreal_real.comp
        ((ht.measurable.mono ht.measurableSpace_le le_rfl).untopD 0))))
  have hx : H x = ∫⁻ w, D w ∂P.restrict B := by
    rw [hH x, ← lintegral_indicator hB]
    apply lintegral_congr
    intro w
    rw [Kyprianou.Ch05.discountedHitPayoffInfV1 (fun t => X t w) x]
    change (if τ w = ⊤ then 0 else D w) = B.indicator D w
    by_cases hw : τ w = ⊤ <;> simp [B, hw]
  calc
    H x * H y = ∫⁻ w, D w * H y ∂P.restrict B := by
      rw [hx, lintegral_mul_const _ hD]
    _ = ∫⁻ w, D w * H (x + y - X (s w) w) ∂P.restrict B := by
      apply lintegral_congr_ae
      apply (ae_restrict_iff' hB).2
      filter_upwards [hv] with w hw hf
      have he : X (s w) w = x := by
        change τ w ≠ ⊤ at hf
        simpa using hw.2 (by simpa [τ] using hf)
      rw [he, add_sub_cancel_left]
    _ = ∫⁻ w, ⨆ t : Ioi (s w), if X t w = x + y
        then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P.restrict B :=
      by
        simp only [hH]
        exact (hMarkov τ ht (x + y)).symm
    _ ≤ H (x + y) := by
      rw [hH]
      apply lintegral_mono' Measure.restrict_le_self
      intro w
      apply iSup_le
      intro t
      exact le_iSup_of_le ⟨t, (zero_le : 0 ≤ s w).trans_lt t.property⟩ le_rfl
