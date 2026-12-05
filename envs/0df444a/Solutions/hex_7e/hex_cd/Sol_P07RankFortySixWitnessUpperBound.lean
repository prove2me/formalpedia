-- Prove2me | solution 1 for P07RankFortySixWitnessUpperBound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T16:28:31.517071+00:00
-- url     : https://prove2.me/submissions/efcdce61-b9f1-4687-b732-357d5a954a03

import Definitions.hex_7d.hex_cb.Def_P07Effective8Rank46
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07MaxWitness

private theorem all_classes_valid : ∀ j : Fin 256, classValid j = true := by decide

private theorem special11 : M.col ⟨11, by decide⟩ = M.col (reps 39) + M.col (reps 42) := by decide
private theorem special13 : M.col ⟨13, by decide⟩ = M.col (reps 38) + M.col (reps 44) := by decide
private theorem special14 : M.col ⟨14, by decide⟩ = M.col (reps 37) + M.col (reps 41) := by decide
private theorem special41 : M.col ⟨41, by decide⟩ = M.col (reps 38) + M.col (reps 41) := by decide
private theorem special42 : M.col ⟨42, by decide⟩ = M.col (reps 37) + M.col (reps 43) := by decide

theorem upper_rank : M.rank ≤ 46 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S := Submodule.span F2 (Set.range (fun k : Fin 46 => M.col (reps k)))
  have hrep (k : Fin 46) : M.col (reps k) ∈ S := Submodule.subset_span ⟨k, rfl⟩
  have hspan (j : Fin 256) : M.col j ∈ S := by
    by_cases h11 : outputs j = outputs ⟨11, by decide⟩
    · have he : M.col j = M.col ⟨11, by decide⟩ := by
        funext i
        simp [Matrix.col, M, h11]
      rw [he, special11]
      exact Submodule.add_mem _ (hrep 39) (hrep 42)
    · by_cases h13 : outputs j = outputs ⟨13, by decide⟩
      · have he : M.col j = M.col ⟨13, by decide⟩ := by
          funext i
          simp [Matrix.col, M, h13]
        rw [he, special13]
        exact Submodule.add_mem _ (hrep 38) (hrep 44)
      · by_cases h14 : outputs j = outputs ⟨14, by decide⟩
        · have he : M.col j = M.col ⟨14, by decide⟩ := by
            funext i
            simp [Matrix.col, M, h14]
          rw [he, special14]
          exact Submodule.add_mem _ (hrep 37) (hrep 41)
        · by_cases h41 : outputs j = outputs ⟨41, by decide⟩
          · have he : M.col j = M.col ⟨41, by decide⟩ := by
              funext i
              simp [Matrix.col, M, h41]
            rw [he, special41]
            exact Submodule.add_mem _ (hrep 38) (hrep 41)
          · by_cases h42 : outputs j = outputs ⟨42, by decide⟩
            · have he : M.col j = M.col ⟨42, by decide⟩ := by
                funext i
                simp [Matrix.col, M, h42]
              rw [he, special42]
              exact Submodule.add_mem _ (hrep 37) (hrep 43)
            · cases hc : chooseRepresentative j with
              | none =>
                have hv := all_classes_valid j
                simp only [classValid, if_neg h11, if_neg h13, if_neg h14,
                  if_neg h41, if_neg h42, hc, decide_eq_true_eq] at hv
                have he : M.col j = 0 := by
                  funext i
                  simp [Matrix.col, M, hv]
                rw [he]
                exact Submodule.zero_mem _
              | some k =>
                have hv := all_classes_valid j
                simp only [classValid, if_neg h11, if_neg h13, if_neg h14,
                  if_neg h41, if_neg h42, hc, decide_eq_true_eq] at hv
                have he : M.col j = M.col (reps k) := by
                  funext i
                  simp [Matrix.col, M, hv]
                rw [he]
                exact hrep k
  rw [Matrix.rank_eq_finrank_span_cols]
  calc
    _ ≤ Module.finrank F2 S := by
      refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      exact hspan j
    _ ≤ 46 := by
      simpa only [S, Set.finrank, Fintype.card_fin] using
        (finrank_range_le_card (R := F2) (fun k : Fin 46 => M.col (reps k)))

end P07MaxWitness

theorem solution : P07MaxWitness.M.rank ≤ 46 := P07MaxWitness.upper_rank

#print axioms solution
