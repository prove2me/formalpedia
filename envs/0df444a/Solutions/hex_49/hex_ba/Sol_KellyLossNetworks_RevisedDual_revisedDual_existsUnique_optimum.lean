-- Prove2me | solution 1 for KellyLossNetworks.RevisedDual.revisedDual_existsUnique_optimum
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-07T09:59:14.077111+00:00
-- url     : https://prove2.me/submissions/c45e985e-e300-45ea-98a0-ec4857bfa782

import Mathlib
import Definitions.hex_44.hex_02.Def_KellyStochasticNetworks_Erlang
import Definitions.hex_87.hex_39.Def_KellyLossNetworks_RevisedDual_Problem
import Theorems.hex_bc.hex_a6.Thm_KellyLossNetworks_RevisedDual_theorem_3_7

open KellyLossNetworks.RevisedDual in
theorem solution {J R : ℕ} (A : Fin J → Fin R → ℕ) (ν : Fin R → ℝ)
    (C : Fin J → ℕ) (hν : ∀ r, 0 < ν r) (hC : ∀ j, 1 ≤ C j) :
    ∃! y : Fin J → ℝ, IsRevisedDualOptimum A ν C y := by
  obtain ⟨y, hy, huniq, -⟩ := theorem_3_7 A ν C hν hC
  exact ⟨y, hy, huniq⟩
