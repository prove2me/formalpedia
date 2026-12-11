-- Prove2me | solution 2 for QuantumAllostery.T20_Kstar_Keff_Reff_product_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:17:59.8435+00:00
-- url     : https://prove2.me/submissions/0858a6bf-484b-47df-bf4a-9a7e2e2e0be7

theorem solution (K gr gp Om : Int) :
    (K * (gr + gp)) * (4 * (Om * Om) * (K * gr + gp)) =
    (K * gr + gp) * (gr + gp) * (4 * K * (Om * Om)) := by
  ac_rfl
