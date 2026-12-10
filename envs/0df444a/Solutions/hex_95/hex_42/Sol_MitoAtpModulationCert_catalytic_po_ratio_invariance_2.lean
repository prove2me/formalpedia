-- Prove2me | solution 2 for MitoAtpModulationCert.catalytic_po_ratio_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:02:25.186321+00:00
-- url     : https://prove2.me/submissions/8afc3adc-f1bd-42a3-95da-bd1c44426636

theorem solution (P_O J_o2 J_atp : Int)
    (hPO : 2 * P_O * J_o2 = J_atp) :
    2 * P_O * (11 * J_o2) = 11 * J_atp := by
  have h1 : 2 * P_O * (11 * J_o2) = 11 * (2 * P_O * J_o2) := by
    calc 2 * P_O * (11 * J_o2) = (2 * P_O * 11) * J_o2 := (Int.mul_assoc (2 * P_O) 11 J_o2).symm
      _ = (11 * (2 * P_O)) * J_o2 := by rw [Int.mul_comm (2 * P_O) 11]
      _ = 11 * (2 * P_O * J_o2) := Int.mul_assoc 11 (2 * P_O) J_o2
  rw [h1, hPO]
