-- Prove2me | solution 1 for MixedPB.multiwinner_greedy_welfare_budget_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:48:51.860576+00:00
-- url     : https://prove2.me/submissions/453779da-1747-4aad-8113-69ef4ba5aae0

import Theorems.hex_4d.hex_e2.Thm_MixedPB_multiwinner_greedy_efficient
import Theorems.hex_dc.hex_8c.Thm_MixedPB_greedy_outcome_feasible

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (v v' : GreedyVariant)
    (B B' : ℝ) (hB : 0 ≤ B) (hBB : B ≤ B')
    (T T' : Finset P) (hT : GreedyRun I B v ∅ T) (hT' : GreedyRun I B' v' ∅ T') :
    welfare I T ≤ welfare I T' ∧ (B = B' → welfare I T = welfare I T') := by
  have h0 : ∀ C : ℝ, 0 ≤ C → costSet I ∅ ≤ C := fun C hC => by simpa [costSet] using hC
  have hfT := (greedy_outcome_feasible I v B ∅ T hT (h0 B hB)).1
  have hle := multiwinner_greedy_efficient I hI v' B' T' hT' T (hfT.trans hBB)
  refine ⟨hle, fun hEq => le_antisymm hle ?_⟩
  subst hEq
  have hfT' := (greedy_outcome_feasible I v' B ∅ T' hT' (h0 B hB)).1
  exact multiwinner_greedy_efficient I hI v B T hT T' hfT'
