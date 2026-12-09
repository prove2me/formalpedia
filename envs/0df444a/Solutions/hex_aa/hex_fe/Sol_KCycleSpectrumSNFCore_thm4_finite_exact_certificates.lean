-- Prove2me | solution 1 for KCycleSpectrumSNFCore.thm4_finite_exact_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:24:18.828978+00:00
-- url     : https://prove2.me/submissions/3da4073d-57d0-4fdc-a5b7-ccfb6bc8d693

import Definitions.hex_d5.hex_33.Def_KCycleSpectrumSNFCore_82Y85R

open KCycleSpectrumSNFCore

theorem solution :
    -- Graham-Pollak nullity certificates (including k=2 even n=6, 8 and sporadic (2,9), (3,20))
    (Nat.gcd 6 4 + Nat.gcd 6 3 - Nat.gcd 6 2 - Nat.gcd (Nat.gcd 6 4) (Nat.gcd 6 3) = 2) ∧
    (Nat.gcd 8 4 + Nat.gcd 8 3 - Nat.gcd 8 2 - Nat.gcd (Nat.gcd 8 4) (Nat.gcd 8 3) = 2) ∧
    (Nat.gcd 9 4 + Nat.gcd 9 3 - Nat.gcd 9 2 - Nat.gcd (Nat.gcd 9 4) (Nat.gcd 9 3) = 2) ∧
    (Nat.gcd 20 12 + Nat.gcd 20 10 - Nat.gcd 20 3 - Nat.gcd (Nat.gcd 20 12) (Nat.gcd 20 10) = 11) ∧
    -- Mixed coprime-singularity SNF parameters: (k, n) = (14, 36) and (14, 40)
    (Nat.gcd 36 14 = 2 ∧ Nat.gcd 36 28 = 4 ∧ Nat.gcd 36 15 = 3 ∧ Nat.gcd 4 3 = 1 ∧
     layerSum 36 14 2 = 42 ∧ 42 / (2 * 3) = 7) ∧
    (Nat.gcd 40 14 = 2 ∧ Nat.gcd 40 28 = 4 ∧ Nat.gcd 40 15 = 5 ∧ Nat.gcd 4 5 = 1 ∧
     layerSum 40 14 2 = 50 ∧ 50 / (2 * 5) = 5) ∧
    -- Nontrivial (D/q) > 1 coprime-singularity SNF parameters: (k, n) = (6, 44) and (6, 63)
    (Nat.gcd 44 6 = 2 ∧ Nat.gcd 44 24 = 4 ∧ Nat.gcd 44 19 = 1 ∧ 4 / 2 = 2 ∧
     layerSum 44 6 4 = 100 ∧ 100 / 2 = 50) ∧
    (Nat.gcd 63 6 = 3 ∧ Nat.gcd 63 36 = 9 ∧ Nat.gcd 63 31 = 1 ∧ 6 / 3 = 2 ∧
     layerSum 63 6 6 = 192 ∧ 192 / 3 = 64) := by
  decide
