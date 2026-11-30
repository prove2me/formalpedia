-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_real_kernel_support
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:29:20.318685+00:00
-- url     : https://prove2.me/submissions/7e14df2a-01c0-4b7d-8f1f-e6f217535e19

import Theorems.hex_0a.hex_9a.Thm_AvramDividend_Classical_avram_wave5_01_actual_intrinsic_marked_measure_global_nonnegative_support_zero
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Map
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

open AvramDividend.Classical
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (ω : Ω) :
    let M : Measure (ℝ × ℝ) :=
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))).map
        (fun p : ℝ≥0 × ℝ => ((p.1 : ℝ), p.2)))
    M (Iic (0 : ℝ) ×ˢ univ) = 0 ∧ M (univ ×ˢ Ici (0 : ℝ)) = 0 := by
  intro M
  let A : Set ℝ≥0 := {u | 0 < u ∧ X.X u ω -
    Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}
  let J : ℝ≥0 → ℝ≥0 × ℝ := fun u => (u, X.X u ω -
    Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)
  let K : Measure (ℝ≥0 × ℝ) := (Measure.count.restrict A).map J
  let f : ℝ≥0 × ℝ → ℝ × ℝ := fun p => ((p.1 : ℝ), p.2)
  have hf : Measurable f := (measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd
  have hneg : K (univ ×ˢ Ici (0 : ℝ)) = 0 :=
    avram_wave5_01_actual_intrinsic_marked_measure_global_nonnegative_support_zero X ω
  change (K.map f) (Iic (0 : ℝ) ×ˢ univ) = 0 ∧
    (K.map f) (univ ×ˢ Ici (0 : ℝ)) = 0
  rw [Measure.map_apply hf (measurableSet_Iic.prod MeasurableSet.univ),
    Measure.map_apply hf (MeasurableSet.univ.prod measurableSet_Ici)]
  constructor
  · have hpre : f ⁻¹' (Iic (0 : ℝ) ×ˢ univ) =
        Iic (0 : ℝ≥0) ×ˢ univ := by
      ext p
      change ((p.1 : ℝ) ≤ 0 ∧ p.2 ∈ (univ : Set ℝ)) ↔
        (p.1 ≤ 0 ∧ p.2 ∈ (univ : Set ℝ))
      constructor
      · rintro ⟨h, hmem⟩
        exact ⟨by exact_mod_cast h,hmem⟩
      · rintro ⟨h,hmem⟩
        exact ⟨by exact_mod_cast h,hmem⟩
    rw [hpre]
    by_cases hJ : AEMeasurable J (Measure.count.restrict A)
    · dsimp [K]
      rw [Measure.map_apply_of_aemeasurable hJ (measurableSet_Iic.prod MeasurableSet.univ)]
      have hpre' : J ⁻¹' (Iic (0 : ℝ≥0) ×ˢ univ) = Iic (0 : ℝ≥0) := by
        ext u
        simp [J]
      rw [hpre',Measure.restrict_apply measurableSet_Iic]
      have hempty : Iic (0 : ℝ≥0) ∩ A = ∅ := by
        ext u
        simp only [mem_inter_iff,mem_Iic,A,mem_ofPred_eq,mem_empty_iff_false,iff_false]
        intro h
        exact (not_lt_of_ge h.1) h.2.1
      rw [hempty,measure_empty]
    · simp [K,Measure.map_of_not_aemeasurable hJ]
  · exact hneg
