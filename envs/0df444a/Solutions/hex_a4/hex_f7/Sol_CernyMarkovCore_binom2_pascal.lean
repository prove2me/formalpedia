-- Prove2me | solution 1 for CernyMarkovCore.binom2_pascal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:35:53.897749+00:00
-- url     : https://prove2.me/submissions/4e438e8f-0825-4dad-a222-3d26a561c629

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (g : Int) :
    binom2x2 (g + 1) - binom2x2 g = 2 * g := by
  dsimp only [binom2x2]
  have h1 : g + 1 - 1 = g := by omega
  rw [h1]
  have h2 : (g + 1) * g - g * (g - 1) = g * (g + 1) - g * (g - 1) := by
    rw [Int.mul_comm (g + 1) g]
  rw [h2, ← Int.mul_sub]
  have h3 : g + 1 - (g - 1) = 2 := by omega
  rw [h3, Int.mul_comm]
