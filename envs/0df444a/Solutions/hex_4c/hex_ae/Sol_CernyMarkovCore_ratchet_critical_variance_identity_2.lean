-- Prove2me | solution 2 for CernyMarkovCore.ratchet_critical_variance_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:40:11.520953+00:00
-- url     : https://prove2.me/submissions/b398d87f-3315-41b0-818b-579e0d3d88a0

import Mathlib.Tactic
import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (m : Int) :
    let G := fun r => r * (r + 1) * (2 * r * r + 2 * r - 1)
    let Vstep := fun r => 2 * r * (4 * r * r - 1)
    G m - G (m - 1) = Vstep m
    ∧ Vstep m - Vstep (m - 1) = 6 * (2 * m - 1) * (2 * m - 1) := by
  intro G Vstep
  constructor <;> simp only [G, Vstep] <;> ring
