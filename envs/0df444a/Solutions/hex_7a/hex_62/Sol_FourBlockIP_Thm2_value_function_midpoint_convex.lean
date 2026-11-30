-- Prove2me | solution 1 for FourBlockIP.Thm2.value_function_midpoint_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:23:04.810053+00:00
-- url     : https://prove2.me/submissions/91f939ef-4a75-4762-99a8-6f1f8e634548

import Theorems.hex_9e.hex_97.Thm_FourBlockIP_Thm2_augment_nfold
import Theorems.hex_db.hex_df.Thm_FourBlockIP_Thm2_nfold_value_midpoint_convex

open FourBlockIP.FPT FourBlockIP.Thm2 in
theorem solution : ∃ c : ℕ, ∀ r s delta : ℕ, ∃ M : ℕ, 0 < M ∧
    M ≤ 2 ^ ((c * (max r 1 + s) * max delta 1) ^ (max r 1 * (max r 1 + s))) ∧
    ∀ (I : Instance), I.r = r → I.s = s → I.delta = delta → 1 ≤ I.n →
      ∀ (r0 : Fin (I.r + I.n * I.s) → ℤ) (fbar : SepConvexExt (I.n * I.t + (I.r + I.n * I.s))),
        EverywhereFinite (augment (fwA I)) fbar →
        IntMidpointConvex (fun z => (valueFn (augment (fwA I)) fbar r0 M z).toReal) := by
  obtain ⟨c, hc⟩ := FourBlockIP.Thm2.nfold_value_midpoint_convex
  refine ⟨c, fun r s delta => ?_⟩
  obtain ⟨M, hM0, hMb, hM⟩ := hc r s (max delta 1)
  refine ⟨M, hM0, hMb, fun I hr hs hd hn r0 fbar hfin => ?_⟩
  obtain ⟨σ, hσ⟩ := FourBlockIP.Thm2.augment_nfold I hn
  subst hr hs hd
  exact hM (augment (fwA I)) σ hσ r0 fbar hfin
