-- Prove2me | solution 1 for QuantumCRNT.T16_L2_dephasing_beats_classical
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:37:45.479844+00:00
-- url     : https://prove2.me/submissions/e8f9557e-2b92-4c08-afb6-6e9b413ecd6f

theorem solution (G g : Int) (h : G < 2 * g) :
    4 * G < 3 * G + 2 * g := by omega
