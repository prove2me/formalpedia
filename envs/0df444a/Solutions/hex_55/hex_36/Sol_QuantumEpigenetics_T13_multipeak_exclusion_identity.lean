-- Prove2me | solution 1 for QuantumEpigenetics.T13_multipeak_exclusion_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:02:05.468432+00:00
-- url     : https://prove2.me/submissions/02f693ef-32cd-47f4-a54a-8254fdfc7536

theorem solution (p q tr2 rdel : Int)
    (htan : p + q - tr2 = rdel) (hgt : q < p) :
    0 < (2 * p - tr2) - rdel ∧ (2 * p - tr2) - rdel = p - q := by
  refine ⟨by omega, by omega⟩
