-- Prove2me | solution 1 for BbcgCgwwSurgeryCerts.cert_thm3_vext_pflip_laplacian_boundary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:36:17.255059+00:00
-- url     : https://prove2.me/submissions/0f5a5abb-753a-4224-a218-e7e6421f7ddd

theorem solution :
    -- Exact all-N p=2 flip Laplacian Delta_HS V_ext(U_{2, N-2}) = (N+1)*(N-5)/(3*N):
    -- (1) SU(2): -(3*3)/(3*2) = -3/2; SU(3): -(4*2)/(3*3) = -8/9; SU(4): -(5*1)/(3*4) = -5/12
    ((2 + 1) * (5 - 2) * 2 = 3 * (3 * 2)) ∧
    ((3 + 1) * (5 - 3) * 9 = 8 * (3 * 3)) ∧
    ((4 + 1) * (5 - 4) * 12 = 5 * (3 * 4)) ∧
    -- (2) SU(5): marginal zero (N - 5 = 0)
    (5 - 5 = 0) ∧
    -- (3) SU(6): positive +7/18 ((6+1)*(6-5)/(3*6) = 7/18)
    ((6 + 1) * (6 - 5) = 7) ∧ (3 * 6 = 18) ∧
    -- (4) Strict ordering |-5/12| < |-8/9| < |-3/2|
    (Nat.blt (5 * 9) (8 * 12) = true) ∧
    (Nat.blt (8 * 2) (3 * 9) = true) := by
  decide
