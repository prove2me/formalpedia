-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.hypercube_qn_symmetric_exact_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:04:14.929153+00:00
-- url     : https://prove2.me/submissions/0857a8bc-ea47-4929-932b-fac93f6ada85

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X
import Theorems.hex_14.hex_3e.Thm_NonlocalBochnerDaviesD4MinimalHealing_mul_nonneg_int

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (n N : Int) (hn : n ≥ 1) (hN : N ≥ 2) :
    -- Row sum identity (cleared by N): N - (N - 1) = 1
    N - (N - 1) = 1 ∧
    -- Strict ordering 1/N < 1 (cleared: 1 < N)
    1 < N ∧
    -- 1x1 off-diagonal block dominance 1/N <= n/2 (cleared: 2 <= n*N)
    2 ≤ n * N ∧
    -- Exponential gap against coherent tensor product (1/2): 1/2 - 1/N = (N - 2)/(2*N) >= 0
    N - 2 ≥ 0 := by
  have hnN : n * N ≥ 2 := by
    have h1 : 0 ≤ (n - 1) * N := mul_nonneg_int (by omega) (by omega)
    have heq : n * N = N + (n - 1) * N := by grind
    omega
  exact ⟨by omega, by omega, hnN, by omega⟩
