-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.equation_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:18:09.804583+00:00
-- url     : https://prove2.me/submissions/2701a408-f84a-4de5-acdb-398daf2ae08c

import Mathlib
import Theorems.hex_47.hex_e8.Thm_ExactDynamicSSSP_ExpectedUpdate_update_engine

open scoped ENNReal NNReal

open ExactDynamicSSSP.ExpectedUpdate in
theorem solution :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (G : WDigraph n) (s : Fin n) (ds : DS n),
      IsReachableState G s ds → ∀ upd : Update n,
        ((applyUpdate ds upd).cost : ℝ) ≤
          K * (1 + ((applyUpdate ds upd).scanned.card : ℝ) +
            ((applyUpdate ds upd).processed.card : ℝ) *
              Real.log (2 + ((applyUpdate ds upd).processed.card : ℝ))) := by
  obtain ⟨K, hK, he⟩ := update_engine
  exact ⟨K, hK, fun n G s ds hds upd => (he n G s ds hds upd).1⟩
