-- Prove2me | solution 2 for PHIP1887.central_jet_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:53.858132+00:00
-- url     : https://prove2.me/submissions/e74cd137-dbfa-4921-ac40-d45286f22708

import Mathlib
theorem solution (y : ℂ) (k : ℕ) :
    (k : ℂ)^2 * (y*(1-y))^k * (1-2*y)^2
      - 2*(k : ℂ)*(y*(1-y))^(k+1)
    = (k : ℂ)^2 * (y*(1-y))^k
      - 2*(k : ℂ)*(2*(k : ℂ)+1)*(y*(1-y))^(k+1) := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
