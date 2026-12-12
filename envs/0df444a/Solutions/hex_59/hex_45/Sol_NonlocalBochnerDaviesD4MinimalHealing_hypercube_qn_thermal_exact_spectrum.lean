-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.hypercube_qn_thermal_exact_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:04:31.581633+00:00
-- url     : https://prove2.me/submissions/176bbe6e-0da2-49e0-85d2-99c9ddf4b123

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X
import Theorems.hex_c7.hex_3d.Thm_NonlocalBochnerDaviesD4MinimalHealing_mul_pos_int

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (n N a b : Int)
    (hN : N ≥ 2) (_ha : a > 0) (hb : b > 0) :
    -- Algebraic simplification of alpha_Q (cleared by 2a):
    (2 * n - 1) * a * a + 3 * a * b - 2 * a * a - 2 * (n - 2) * a * a = a * (a + 3 * b) ∧
    -- Algebraic eigenvalue on 1 (cleared by 2*N):
    N * (a + 3 * b) - 4 * b * (N - 1) = N * (a - b) + 4 * b ∧
    -- Strict dominance eig(1) < eig(1^perp) (cleared: 4*b*(N - 1) > 0):
    4 * b * (N - 1) > 0 ∧
    -- At a = b = 1/2 (cleared by 4*N): N*(a-b) + 4*b = 4*b (i.e. 1/N!)
    (a = b → N * (a - b) + 4 * b = 4 * b) ∧
    -- Critical point identity: N*(a - b) + 4*b = N*a - (N - 4)*b
    N * (a - b) + 4 * b = N * a - (N - 4) * b ∧
    -- Exact crossover between nonlocal w=0^n branch ((a-b)/2 + 2b/N) and 1x1 off-diag branch (((2n+1)a-b)/2):
    --   Cleared by 2*N: N*((2n+1)*a - b) - (N*(a - b) + 4*b) = 2*(n*N*a - 2*b)  (crosses at a/b = 2/(n*N) = 1/(n*2^{n-1})!)
    N * ((2 * n + 1) * a - b) - (N * (a - b) + 4 * b) = 2 * (n * N * a - 2 * b) := by
  have hbN : b * (N - 1) > 0 := mul_pos_int hb (by omega)
  refine ⟨by grind, by grind, ?_, ?_, by grind, by grind⟩
  · have heq : 4 * b * (N - 1) = 4 * (b * (N - 1)) := by grind
    omega
  · intro hab; subst hab; grind
