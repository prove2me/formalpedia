-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.hamming_all_dq_exact_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T08:58:50.234103+00:00
-- url     : https://prove2.me/submissions/00a04bd7-43a1-4109-9ecf-1d50b2b8d60b


theorem solution (d q v : Int) (_hd : d ≥ 2) (hq : q ≥ 2) (hv : v ≥ 4) :
    let k := d * (q - 1)
    let a1 := q - 2
    let c2 := (2 : Int)
    let f8 (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f8 (q - 2) = 2 * (q + 2) ∧
    f8 (-1) = 6 * q ∧
    (a1 * v + 4) * c2 < f8 (q - 2) * v ∧
    f8 (q - 2) < f8 (-1) := by
  intros
  first
    | (exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›) ‹_›)
    | (exact Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›)
    | (exact Int.mul_nonneg ‹_› ‹_›)
    | grind
    | omega
