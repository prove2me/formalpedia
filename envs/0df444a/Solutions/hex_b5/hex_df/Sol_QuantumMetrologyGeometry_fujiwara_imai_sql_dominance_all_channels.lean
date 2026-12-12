-- Prove2me | solution 1 for QuantumMetrologyGeometry.fujiwara_imai_sql_dominance_all_channels
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:31:12.929681+00:00
-- url     : https://prove2.me/submissions/d2cb025e-4ef0-41b4-ba6b-bc3538465c7d

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution
    (N a b : Int) (hN : 1 ≤ N) (ha : 0 < a) (hab : a < b) :
    -- (1) Erasure: N^2*(b-a)/(b+(N-1)*a) < N*(b-a)/a
    N * N * (b - a) * a < N * (b - a) * (b + (N - 1) * a) ∧
    -- (2) Dephasing: N^2*a^2/(b^2+(N-1)*(b^2-a^2)) < N*a^2/(b^2-a^2)
    N * N * (a * a) * (b * b - a * a) < N * (a * a) * (b * b + (N - 1) * (b * b - a * a)) ∧
    -- (3) Qubit Depolarizing: 2N^2 s^2 / ((1+s) + (N-1)(1-s)(1+2s)) < 2N s^2 / ((1-s)(1+2s))
    N * (b - a) * (b + 2 * a) < b * (b + a) + (N - 1) * (b - a) * (b + 2 * a) ∧
    -- (4) Amplitude Damping: 4*N^2*(b-a)/(4*b+(N-4)*a) < 4*N*(b-a)/a
    4 * N * N * (b - a) * a < 4 * N * (b - a) * (4 * b + (N - 4) * a) := by
  have hba : 0 < b - a := by omega
  have hNba : 0 < N * (b - a) := Int.mul_pos (by omega) hba
  have ha2 : 0 < a * a := Int.mul_pos ha ha
  have hNa2 : 0 < N * (a * a) := Int.mul_pos (by omega) ha2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpos : 0 < N * (b - a) * (b - a) := Int.mul_pos hNba hba
    grind
  · have hpos : 0 < N * (a * a) * (a * a) := Int.mul_pos hNa2 ha2
    grind
  · have hpos : 0 < 2 * (a * a) := Int.mul_pos (by omega) ha2
    have hid :
        (b * (b + a) + (N - 1) * (b - a) * (b + 2 * a)) -
        N * (b - a) * (b + 2 * a) = 2 * (a * a) := by grind
    omega
  · have hpos : 0 < (16 * N) * ((b - a) * (b - a)) :=
      Int.mul_pos (by omega) (Int.mul_pos hba hba)
    grind
