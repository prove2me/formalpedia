-- Prove2me | solution 1 for QuantumImmunology.T05_bloch_affinity_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:24:47.139214+00:00
-- url     : https://prove2.me/submissions/bcc5f180-113b-4884-99a6-4a539ef087da

theorem solution (rx ry rz sx sy sz : Int) :
    -- 2 * Tr(rho * sigma) = 1 + r . s
    let dot := rx * sx + ry * sy + rz * sz
    (1 + dot) - 1 = dot := by
  dsimp only
  omega
