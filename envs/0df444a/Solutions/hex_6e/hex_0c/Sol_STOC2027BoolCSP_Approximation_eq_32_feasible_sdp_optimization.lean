-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.eq_32_feasible_sdp_optimization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:40:05.767609+00:00
-- url     : https://prove2.me/submissions/18c05f3b-cd17-4a96-856a-ef0ac6ff27dd

import Theorems.hex_9a.hex_7b.Thm_STOC2027BoolCSP_Approximation_eq_32_solver_correct
import Theorems.hex_65.hex_c1.Thm_STOC2027BoolCSP_Approximation_eq_32_solver_machine

open STOC2027BoolCSP.Approximation

theorem solution (k : ℕ) (hk : 5 ≤ k) :
    ∃ (Mach : CoinMachine) (P : Polynomial ℕ), ∀ C : ConjInstance k, C.Normalized →
      ∀ τ : ℚ, 0 < τ → τ ≤ 1 →
        ∃ G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ,
          Mach.HaltsWithin (C.code ++ ratCode τ) []
            (P.eval (1 + (C.code ++ ratCode τ).length + precBits τ)) (gramCode G) ∧
          C.Feasible (ratToReal G) ∧
          C.sdpValue - τ ≤ C.objective (ratToReal G) := by
  obtain ⟨Mach, P, hM⟩ := eq_32_solver_machine k hk
  refine ⟨Mach, P, fun C hC τ hτ hτ1 => ⟨SDPSolver.sdpSolve C τ, hM C hC τ hτ hτ1, ?_⟩⟩
  exact eq_32_solver_correct k hk C hC τ hτ hτ1
