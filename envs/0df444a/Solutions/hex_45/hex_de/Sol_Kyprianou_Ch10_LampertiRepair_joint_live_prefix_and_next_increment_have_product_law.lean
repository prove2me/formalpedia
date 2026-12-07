-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.joint_live_prefix_and_next_increment_have_product_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:26:46.447679+00:00
-- url     : https://prove2.me/submissions/5a419a22-3ca9-40d7-a2af-b8a740e9cff3

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
set_option autoImplicit false

theorem solution {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → T) (hX : Measurable X)
    (D : Ω → ℝ) (hD : Measurable D)
    (S R : Set Ω)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hLaw : ∀ B : Set T, MeasurableSet B →
      Measure.map D (P.restrict ((X ⁻¹' B) ∩ R)) = P ((X ⁻¹' B) ∩ S) • μ) :
    Measure.map (fun w => (X w,D w)) (P.restrict R) =
      (Measure.map X (P.restrict S)).prod μ := by
  have hm : Measurable (fun w => (X w,D w)) := hX.prodMk hD
  apply Measure.ext_prod
  intro B C hB hC
  let A := X ⁻¹' B
  have hA : MeasurableSet A := hX hB
  rw [Measure.map_apply hm (hB.prod hC), Measure.prod_prod,
    Measure.map_apply hX hB, Measure.restrict_apply hA]
  have H := congrArg (fun M : Measure ℝ => M C) (hLaw B hB)
  rw [Measure.map_apply hD hC, Measure.restrict_apply (hD hC), Measure.smul_apply] at H
  rw [Measure.restrict_apply (hm (hB.prod hC))]
  change P ((A ∩ D ⁻¹' C) ∩ R) = P (A ∩ S) * μ C
  have e : (A ∩ D ⁻¹' C) ∩ R = (D ⁻¹' C) ∩ (A ∩ R) := by
    ext w
    simp only [mem_inter_iff]
    tauto
  rw [e]
  exact H
