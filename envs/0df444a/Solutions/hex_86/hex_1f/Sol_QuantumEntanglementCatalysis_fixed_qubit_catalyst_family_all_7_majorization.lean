-- Prove2me | solution 1 for QuantumEntanglementCatalysis.fixed_qubit_catalyst_family_all_7_majorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:32:52.505679+00:00
-- url     : https://prove2.me/submissions/e3aa4484-0250-4bb4-9cd4-e5b2f9534937

theorem solution (a b : Int) (ha : 0 < a) :
    let p1c1 := 100 * b - 510 * a; let p1c2 := 60 * b - 306 * a
    let p2c1 := 215 * a; let p3c1 := 190 * a
    let p2c2 := 129 * a; let p3c2 := 114 * a; let p4c1 := 105 * a
    let q1c1 := 100 * b - 500 * a; let q1c2 := 60 * b - 300 * a
    let q2c1 := 200 * a; let q3c1 := 200 * a
    let q2c2 := 120 * a; let q3c2 := 120 * a; let q4c1 := 100 * a
    (q1c1 - p1c1 = 10 * a) ∧
    ((q1c1 + q1c2) - (p1c1 + p1c2) = 16 * a) ∧
    ((q1c1 + q1c2 + q2c1) - (p1c1 + p1c2 + p2c1) = a) ∧
    ((q1c1 + q1c2 + q2c1 + q3c1) - (p1c1 + p1c2 + p2c1 + p3c1) = 11 * a) ∧
    ((q1c1 + q1c2 + q2c1 + q3c1 + q2c2) - (p1c1 + p1c2 + p2c1 + p3c1 + p2c2) = 2 * a) ∧
    ((q1c1 + q1c2 + q2c1 + q3c1 + q2c2 + q3c2) - (p1c1 + p1c2 + p2c1 + p3c1 + p2c2 + p3c2) = 8 * a) ∧
    ((q1c1 + q1c2 + q2c1 + q3c1 + q2c2 + q3c2 + q4c1) - (p1c1 + p1c2 + p2c1 + p3c1 + p2c2 + p3c2 + p4c1) = 3 * a) ∧
    0 < a := by
  dsimp only
  omega
