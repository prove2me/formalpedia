-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.kneser_kg_n2_unconditional_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:56:54.064365+00:00
-- url     : https://prove2.me/submissions/6d6ed125-d105-4738-901e-1c1ba642af25

import Theorems.hex_51.hex_98.Thm_SrgQuantumRicciMasterEquation_sq_nonneg_int

open SrgQuantumRicciMasterEquation

theorem solution (n : Int) (hn : n ≥ 6) :
    let v2 := n * (n - 1)              -- 2 * v
    let k2 := (n - 2) * (n - 3)        -- 2 * k
    let lam2 := (n - 4) * (n - 5)      -- 2 * lam
    let mu2 := (n - 3) * (n - 4)       -- 2 * mu
    -- 4*mu_orig * parab_margin_num = 2*k2*mu2 - 8*k2 + 8*mu2 - lam2^2; check * v2 > 16 * mu2:
    (2 * k2 * mu2 - 8 * k2 + 8 * mu2 - lam2 * lam2) * v2 > 16 * mu2 := by
  dsimp only
  have hm : n - 6 ≥ 0 := by omega
  let m := n - 6
  have hn_eq : n = m + 6 := by omega
  have hm2 : m * m ≥ 0 := sq_nonneg_int m
  have hm3 : m * m * m ≥ 0 := Int.mul_nonneg hm2 hm
  have hm4 : (m * m) * (m * m) ≥ 0 := Int.mul_nonneg hm2 hm2
  have hm5 : (m * m) * (m * m) * m ≥ 0 := Int.mul_nonneg hm4 hm
  have hm6 : (m * m * m) * (m * m * m) ≥ 0 := Int.mul_nonneg hm3 hm3
  have hd : (2 * ((n - 2) * (n - 3)) * ((n - 3) * (n - 4))
      - 8 * ((n - 2) * (n - 3)) + 8 * ((n - 3) * (n - 4))
      - ((n - 4) * (n - 5)) * ((n - 4) * (n - 5))) * (n * (n - 1))
      - 16 * ((n - 3) * (n - 4))
      = (m * m * m) * (m * m * m) + 29 * ((m * m) * (m * m) * m) + 321 * ((m * m) * (m * m))
        + 1739 * (m * m * m) + 4802 * (m * m) + 6212 * m + 2664 := by
    rw [hn_eq]; grind
  omega
