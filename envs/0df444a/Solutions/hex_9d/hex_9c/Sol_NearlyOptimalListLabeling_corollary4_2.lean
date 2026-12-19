-- Prove2me | solution 2 for NearlyOptimalListLabeling.corollary4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:17:12.446626+00:00
-- url     : https://prove2.me/submissions/2a9fb13f-b05f-4e53-8436-4c8b5eba0936
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_24.hex_45.Def_NearlyOptimalListLabeling_Problem
import Theorems.hex_37.hex_5d.Thm_NearlyOptimalListLabeling_half_array_bound
import Theorems.hex_f6.hex_46.Thm_NearlyOptimalListLabeling_full_array_of_half_array
set_option autoImplicit false
open NearlyOptimalListLabeling
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, BatchBound n 0 n (C * fullRate n) :=
  NearlyOptimalListLabeling.full_array_of_half_array NearlyOptimalListLabeling.half_array_bound
