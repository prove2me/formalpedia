-- Prove2me | solution 1 for MitoUscDressedThermoCert.strict_positive_zpe_shift_all_detunings
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:35:19.211786+00:00
-- url     : https://prove2.me/submissions/d72ff300-fcb1-4c65-89fa-fe97fbf4ebb0

theorem solution (S U g : Int)
    (hS : 0 <= S) (hU : 0 <= U) (hg : 0 < g)
    (hEq : S * S = U * U + 4 * (g * g)) :
    U < S := by
  have hg2 : 0 < g * g := Int.mul_pos hg hg
  have hLt : U * U < S * S := by omega
  by_cases h : U < S
  · exact h
  · have hSleU : S <= U := by omega
    have h1 : S * S <= S * U := Int.mul_le_mul_of_nonneg_left hSleU hS
    have h2 : S * U <= U * U := Int.mul_le_mul_of_nonneg_right hSleU hU
    omega
