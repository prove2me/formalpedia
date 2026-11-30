-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.Aux.sampleProbability_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:50:05.036526+00:00
-- url     : https://prove2.me/submissions/d589c774-38b0-4f61-a160-c4441e540b35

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
theorem solution {n : ℕ} (p : ℝ) (E : Finset (Fin n) → Prop) :
    sampleProbability p E =
      ∑ S ∈ Finset.univ.filter E, (probabilityParameter p : ℝ) ^ S.card *
        (1 - (probabilityParameter p : ℝ)) ^ (n - S.card) := by
  unfold sampleProbability
  set μ := ProbabilityTheory.setBernoulli (Set.univ : Set (Fin n)) (probabilityParameter p)
  have hset : {S : Set (Fin n) | E S.toFinset} =
      ((Finset.univ.filter E).image (fun S : Finset (Fin n) => (S : Set (Fin n))) :
        Set (Set (Fin n))) := by
    ext S
    simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_image]
    constructor
    · intro h; exact ⟨S.toFinset, h, by simp⟩
    · rintro ⟨T, hT, rfl⟩; simpa using hT
  rw [show (fun S : Set (Fin n) => E S.toFinset) = fun S => S ∈ {S : Set (Fin n) | E S.toFinset}
    from rfl]
  simp only [Set.setOf_mem_eq]
  rw [hset, ← MeasureTheory.sum_measureReal_singleton, Finset.sum_image
    (fun a _ b _ h => Finset.coe_injective h)]
  exact Finset.sum_congr rfl fun S _ => BR_single _ S
