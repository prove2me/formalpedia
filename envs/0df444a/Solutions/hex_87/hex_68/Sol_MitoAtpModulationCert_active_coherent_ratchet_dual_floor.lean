-- Prove2me | solution 1 for MitoAtpModulationCert.active_coherent_ratchet_dual_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:01:34.229797+00:00
-- url     : https://prove2.me/submissions/d10d6b74-b359-4060-9f7b-11ec225adfd7

theorem solution (P_in P_maint P_atp P_loss : Int)
    (hM : 0 <= P_maint) (hA : 0 <= P_atp) (hL : 0 <= P_loss)
    (hBal : P_maint + P_atp + P_loss = P_in) :
    P_maint <= P_in /\ P_atp <= P_in /\ P_maint + P_atp <= P_in := by
  omega
