-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.mul_ge_mul_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:31:34.367835+00:00
-- url     : https://prove2.me/submissions/cd3a72fe-5b95-45d9-ae05-dfa796674d88

theorem solution {a b c d : Int} (hab : a ≥ b) (hcd : c ≥ d)
    (hb : b ≥ 0) (hd : d ≥ 0) : a * c ≥ b * d := by
  have h1 : (a - b) * c ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h2 : b * (c - d) ≥ 0 := Int.mul_nonneg hb (by omega)
  have heq : a * c - b * d = (a - b) * c + b * (c - d) := by grind
  omega
