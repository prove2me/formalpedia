-- Prove2me | solution 2 for QuantumAllostery.T09_K1_ceiling_rationalization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:15:16.635435+00:00
-- url     : https://prove2.me/submissions/e5b4dc2f-69d4-4845-8e2e-3cb84cf8e01f

theorem solution :
    (3 * 3 - 4 * 2 : Int) = 1 ∧
    -- Exact rational bracket: 4 - 2*sqrt(2) in (11715/10000, 11716/10000)
    -- <=> 2*sqrt(2) in (28284/10000, 28285/10000) <=> 8 in (2.8284^2, 2.8285^2)
    (28284 * 28284 : Int) < 8 * 10000 * 10000 ∧
    (8 * 10000 * 10000 : Int) < (28285 * 28285 : Int) :=
  ⟨by omega, by omega, by omega⟩
