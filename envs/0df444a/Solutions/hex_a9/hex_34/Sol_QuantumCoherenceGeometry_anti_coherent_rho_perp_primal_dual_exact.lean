-- Prove2me | solution 1 for QuantumCoherenceGeometry.anti_coherent_rho_perp_primal_dual_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:25:04.636055+00:00
-- url     : https://prove2.me/submissions/c0d353a3-8fad-4f8d-b2fa-fa83462ade33

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (d : Int) (hd : 2 ≤ d) :
    let D := d * (d - 1)
    let a := d - 1
    let b := (-1 : Int)
    0 < D ∧
    d * a = D ∧
    d * (d - 1) * (Int.natAbs b : Int) = D ∧
    -- Primal mixture (d - 1)*rho_perp + |+_d><+_d| = I_d (scaled by D):
    -- diagonal entry: (d - 1)*a + (d - 1) = d*(d - 1) = D;
    -- off-diagonal entry: (d - 1)*b + (d - 1) = 0:
    (d - 1) * a + (d - 1) = D ∧
    (d - 1) * b + (d - 1) = 0 ∧
    -- Dual witness W_- = d/(d-1)*(I_d - |+><+|) inner product:
    -- d*a*a + d*(d-1)*b*b = d*(d-1)*(d-1 + 1) = d*D (giving Tr(W_- rho_perp) = d/(d-1)):
    d * (a * a) + d * (d - 1) * (b * b) = d * D := by
  have hpos : 0 < d * (d - 1) := mul_pos_int (by omega) (by omega)
  exact ⟨hpos, by grind, by grind, by grind, by grind, by grind⟩
