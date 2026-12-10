-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.zero_loss_bioenergetic_impossibility
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:13:57.27557+00:00
-- url     : https://prove2.me/submissions/4cb3ff13-aade-4f31-947f-224b04341e44

theorem solution (P_sig R_min E_bit0 eta_num eta_den : Int)
    (hP : 0 < P_sig) (hR : 0 < R_min) (hE : 0 < E_bit0)
    (heta_pos : 0 < eta_num) (heta_le : eta_num <= eta_den)
    (hfail : P_sig <= R_min * E_bit0) :
    P_sig * eta_num <= R_min * E_bit0 * eta_den := by
  have h1 : P_sig * eta_num <= P_sig * eta_den := Int.mul_le_mul_of_nonneg_left heta_le (by omega)
  have h2 : P_sig * eta_den <= (R_min * E_bit0) * eta_den :=
    Int.mul_le_mul_of_nonneg_right hfail (by omega)
  have _ := hR; have _ := hE; have _ := heta_pos
  omega
