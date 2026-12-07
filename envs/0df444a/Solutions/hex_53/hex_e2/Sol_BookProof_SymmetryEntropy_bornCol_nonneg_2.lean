-- Prove2me | solution 2 for BookProof.SymmetryEntropy.bornCol_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:02:04.962757+00:00
-- url     : https://prove2.me/submissions/9ae28cc2-f649-450a-9894-522531ce49a5

-- Generated from ChapterSymmetryEntropy.lean — theorem BookProof.SymmetryEntropy.bornCol_nonneg
import Definitions.hex_d1.hex_2d.Def_ChapterMarkovEntropy
import Definitions.hex_27.hex_60.Def_ChapterReconstruct
import Mathlib
import Definitions.hex_7f.hex_1a.Def_ChapterSymmetryEntropy
open BookProof.SymmetryEntropy



open Finset
open BookProof.ChapterMarkovEntropy (entropy)
open BookProof.ChapterReconstruct (IsDeterministicCol)

variable {n : ℕ}
theorem solution (U : Fin n → Fin n → ℂ) (a : Fin n) (k : Fin n) :
    0 ≤ bornCol U a k := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
