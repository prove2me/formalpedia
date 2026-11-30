-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.Aux.independentProbability_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:53:08.449757+00:00
-- url     : https://prove2.me/submissions/bcd1c723-5578-4a41-8f3c-04864ca8ac17

import Definitions.hex_7b.hex_40.Def_ThinningSprinkling306_ToughCycles_Sampling

open ThinningSprinkling306.ToughCycles

lemma BR_single {n : ℕ} (q : unitInterval) (S : Finset (Fin n)) :
    (ProbabilityTheory.setBernoulli (Set.univ : Set (Fin n)) q).real {(S : Set (Fin n))} =
      (q : ℝ) ^ S.card * (1 - (q : ℝ)) ^ (n - S.card) := by
  rw [ProbabilityTheory.setBernoulli_real_singleton q (Set.subset_univ _) Set.finite_univ]
  congr 2
  · simp
  · rw [← Set.compl_eq_univ_diff, Set.ncard_eq_toFinset_card']
    simp [Finset.card_compl]

open Classical in
theorem solution {n r : ℕ} (p : Fin r → ℝ)
    (E : (Fin r → Finset (Fin n)) → Prop) :
    independentProbability p E =
      ∑ U ∈ Finset.univ.filter E, ∏ i, ((probabilityParameter (p i) : ℝ) ^ (U i).card *
        (1 - (probabilityParameter (p i) : ℝ)) ^ (n - (U i).card)) := by
  unfold independentProbability
  set μ := MeasureTheory.Measure.pi fun i : Fin r =>
    ProbabilityTheory.setBernoulli (Set.univ : Set (Fin n)) (probabilityParameter (p i))
  have hset : {S : Fin r → Set (Fin n) | E (fun i => (S i).toFinset)} =
      ((Finset.univ.filter E).image (fun U : Fin r → Finset (Fin n) => fun i => (U i : Set (Fin n))) :
        Set (Fin r → Set (Fin n))) := by
    ext S
    simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_image]
    constructor
    · intro h; exact ⟨fun i => (S i).toFinset, h, by funext i; simp⟩
    · rintro ⟨T, hT, rfl⟩; simpa using hT
  rw [show (fun S : Fin r → Set (Fin n) => E (fun i => (S i).toFinset)) =
      fun S => S ∈ {S : Fin r → Set (Fin n) | E (fun i => (S i).toFinset)} from rfl]
  simp only [Set.setOf_mem_eq]
  rw [hset, ← MeasureTheory.sum_measureReal_singleton, Finset.sum_image
    (fun a _ b _ h => funext fun i => Finset.coe_injective (congrFun h i))]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← MeasureTheory.measureReal_def, BR_single]
