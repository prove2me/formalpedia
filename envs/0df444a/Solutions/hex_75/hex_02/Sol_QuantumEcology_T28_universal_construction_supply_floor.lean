-- Prove2me | solution 1 for QuantumEcology.T28_universal_construction_supply_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:19:51.066947+00:00
-- url     : https://prove2.me/submissions/d0375324-e687-474e-a451-502fbe4de5f9

theorem solution (g0 c : Int) (hg0 : g0 ≥ 0) (hc : c ≥ 1) :
    (g0 + 1) * c ≥ 1 := by
  have h1 : g0 + 1 ≥ 1 := by omega
  have := Int.mul_le_mul h1 hc (by decide : (0 : Int) ≤ 1) (by omega)
  omega
