-- Prove2me | solution 1 for HunterOddResolution.n3_higher_degree_root_brackets_k3_k4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:53:23.772022+00:00
-- url     : https://prove2.me/submissions/82189484-a9da-499d-aa7a-728e84a62361

theorem solution :
    let Q6 (p q : Int) : Int :=
      p^5 + 2 * p^4 * q - 6 * p^3 * q^2 + 8 * p^2 * q^3 - 5 * p * q^4 - 6 * q^5
    let Q8 (p q : Int) : Int :=
      p^7 + 4 * p^6 * q - 12 * p^5 * q^2 + 20 * p^4 * q^3 - 25 * p^3 * q^4
      + 24 * p^2 * q^5 - 14 * p * q^6 - 8 * q^7
    Q6 142972 100000 < 0 ∧ Q6 142973 100000 > 0 ∧
    Q8 134444 100000 < 0 ∧ Q8 134445 100000 > 0 := by
  decide
