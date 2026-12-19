-- Prove2me | solution 1 for PrimeGap186.resample_fragment_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:46:31.437966+00:00
-- url     : https://prove2.me/submissions/ef16deb9-738b-4260-bd63-224a5dd06ef0

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set
open scoped ENNReal
theorem solution (P : ℤ → Measure (FiniteMeasure ℝ)) [∀ i, IsProbabilityMeasure (P i)]
    (j : ℤ) (f : (ℤ → FiniteMeasure ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f ω ∂Measure.infinitePi P) =
      ∫⁻ ω, ∫⁻ a, f (Function.update ω j a) ∂P j ∂Measure.infinitePi P := by
  let Q := Measure.infinitePi P
  let U := fun p : (ℤ → FiniteMeasure ℝ) × FiniteMeasure ℝ => Function.update p.1 j p.2
  have hm : Measurable U := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i = j
    · subst i; simpa [U] using (show Measurable (fun p : (ℤ → FiniteMeasure ℝ) × FiniteMeasure ℝ => p.2) from measurable_snd)
    · simpa [U,Function.update_of_ne h] using
        (show Measurable (fun p : (ℤ → FiniteMeasure ℝ) × FiniteMeasure ℝ => p.1 i)
          from (measurable_pi_apply i).comp measurable_fst)
  have he : (Q.prod (P j)).map U = Measure.infinitePi P := by
    apply Measure.eq_infinitePi
    intro s t ht
    rw [Measure.map_apply hm (MeasurableSet.pi (Set.to_countable _) (fun i _ => ht i))]
    by_cases h : j ∈ s
    · have eq : U ⁻¹' (Set.pi (↑s) t) = (Set.pi (↑(s.erase j)) t) ×ˢ t j := by
        ext p
        constructor
        · intro hp
          refine ⟨?_,by simpa [U] using hp j h⟩
          intro i hi
          obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
          simpa [U,Function.update_of_ne hne] using hp i hi'
        · rintro ⟨ha,hb⟩ i hi
          by_cases hij : i = j
          · subst i; simpa [U] using hb
          · simpa [U,Function.update_of_ne hij] using ha i (Finset.mem_erase.mpr ⟨hij,hi⟩)
      rw [eq,Measure.prod_prod,Measure.infinitePi_pi P (fun i _ => ht i),Finset.prod_erase_mul _ _ h]
    · have eq : U ⁻¹' (Set.pi (↑s) t) = (Set.pi (↑s) t) ×ˢ (univ : Set (FiniteMeasure ℝ)) := by
        ext p
        constructor
        · intro hp
          refine ⟨?_,trivial⟩
          intro i hi
          have hij : i ≠ j := by rintro rfl; exact h hi
          simpa [U,Function.update_of_ne hij] using hp i hi
        · rintro ⟨ha,_⟩ i hi
          have hij : i ≠ j := by rintro rfl; exact h hi
          simpa [U,Function.update_of_ne hij] using ha i hi
      rw [eq,Measure.prod_prod,measure_univ,mul_one,Measure.infinitePi_pi P (fun i _ => ht i)]
  calc
    _ = ∫⁻ ω, f ω ∂(Q.prod (P j)).map U := by rw [he]
    _ = _ := by
      rw [lintegral_map hf hm,lintegral_prod (fun p => f (U p)) (hf.comp hm).aemeasurable]
