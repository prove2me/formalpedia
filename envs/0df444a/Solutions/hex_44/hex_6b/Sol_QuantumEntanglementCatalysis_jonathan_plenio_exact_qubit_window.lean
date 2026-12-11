-- Prove2me | solution 1 for QuantumEntanglementCatalysis.jonathan_plenio_exact_qubit_window
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:35:24.235564+00:00
-- url     : https://prove2.me/submissions/436ef3c4-33a9-44b0-b013-8a6873a9950f

theorem solution :
    -- Endpoint x = 2/3 (c = (3, 2)/5, scale by 500):
    -- p x c = (120, 120, 80, 80, 30, 30, 20, 20)
    -- q x c = (150, 100, 75, 75, 50, 50, 0, 0)
    (120 ≤ 150) ∧ (240 ≤ 250) ∧ (320 ≤ 325) ∧ (400 ≤ 400) ∧
    (430 ≤ 450) ∧ (460 ≤ 500) ∧ (480 ≤ 500) ∧
    -- Strict window width 3/5 < 2/3:
    3 * 3 < 2 * 5 ∧
    -- Endpoint x = 3/5 (c = (5, 3)/8, scale by 800):
    -- p x c = (200, 200, 120, 120, 50, 50, 30, 30)
    -- q x c = (250, 150, 125, 125, 75, 75, 0, 0)
    (200 ≤ 250) ∧ (400 ≤ 400) ∧ (520 ≤ 525) ∧ (640 ≤ 650) ∧
    (690 ≤ 725) ∧ (740 ≤ 800) ∧ (770 ≤ 800) := by
  omega
