-- Prove2me | solution 1 for TwoTorsionPyramidsAndP5P6Core.thm4_finite_exact_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:56:41.044371+00:00
-- url     : https://prove2.me/submissions/3b379344-1059-4dd3-9e81-0d2711b3e094

import Definitions.hex_6e.hex_9b.Def_TwoTorsionPyramidsAndP5P6Core_8WSTV9

open TwoTorsionPyramidsAndP5P6Core

theorem solution :
    -- Dual weights and wing invariants at k=13, q=3 (q+1=4, c=-1, c+=3):
    (lambdaPos 3 (-1) 1 = 1 ∧ lambdaPos 3 (-1) 2 = -2 ∧ lambdaPos 3 (-1) 3 = -5 ∧
     lambdaNeg 3 (-1) 1 = 15 ∧ lambdaNeg 3 (-1) 2 = 26 ∧ lambdaNeg 3 (-1) 3 = 37) ∧
    -- Dual weights and wing invariants at k=13, q=5 (q+1=6, c=0, c+=2):
    (lambdaPos 5 0 1 = 7 ∧ lambdaPos 5 0 4 = 10 ∧ lambdaPos 5 0 5 = 11 ∧
     lambdaNeg 5 0 1 = 17 ∧ lambdaNeg 5 0 4 = 50 ∧ lambdaNeg 5 0 5 = 61) ∧
    -- Dual weights and wing invariants at k=9, q=7 (q+1=8, c=1, c+=1):
    (2 * lambdaPos 7 1 0 = 16 ∧ 2 * lambdaPos 7 1 6 = 124 ∧ lambdaPos 7 1 7 = 71 ∧
     2 * lambdaNeg 7 1 6 = 100 ∧ lambdaNeg 7 1 7 = 57) := by
  decide
