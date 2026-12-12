-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.hamming_all_dq_exact_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:08:31.98538+00:00
-- url     : https://prove2.me/submissions/6f55b052-c011-4266-beef-b101a5559601

theorem solution (d q v : Int) (_hd : d ≥ 2) (hq : q ≥ 2) (hv : v ≥ 4) :
    let k := d * (q - 1)
    let a1 := q - 2
    let c2 := (2 : Int)
    let f8 (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f8 (q - 2) = 2 * (q + 2) ∧
    f8 (-1) = 6 * q ∧
    (a1 * v + 4) * c2 < f8 (q - 2) * v ∧
    f8 (q - 2) < f8 (-1) := by
  dsimp only
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have heq : (4 * ((q - 2) * (q - 2) - (q - 2) * (q - 2)) + (2 * (d * (q - 1)) + (q - 2)) * 2
               - 4 * (d * (q - 1)) + 4 * 2) * v - ((q - 2) * v + 4) * 2
               = 8 * v - 8 := by grind
    omega
  · have heq : (4 * ((-1) * (-1) - (q - 2) * (-1)) + (2 * (d * (q - 1)) + (q - 2)) * 2 - 4 * (d * (q - 1)) + 4 * 2)
               - (4 * ((q - 2) * (q - 2) - (q - 2) * (q - 2)) + (2 * (d * (q - 1)) + (q - 2)) * 2 - 4 * (d * (q - 1)) + 4 * 2)
               = 4 * q - 4 := by grind
    omega
