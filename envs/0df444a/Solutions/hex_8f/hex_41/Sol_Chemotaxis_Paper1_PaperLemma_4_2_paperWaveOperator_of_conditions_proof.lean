-- Prove2me | solution 1 for Chemotaxis.Paper1.PaperLemma_4_2_paperWaveOperator_of_conditions_proof
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:24:30.103349+00:00
-- url     : https://prove2.me/submissions/94be906a-824f-479d-a075-d988959b8a84

import Definitions.hex_d2.hex_6e.Def_Chemotaxis_Paper1_WaveLemma42Paper
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
open Chemotaxis

theorem solution
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D)
    (u : ℝ → ℝ) (hu : InWaveTrapSet κ M u) :
    IsPaperFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
      (Set.Ioi (lowerBarrierXMinus κ κtilde D)) :=
  PaperLemma_4_2_paperWaveOperator_from_components hcond hD
    (PaperLemma42LogisticEstimate_of_conditions hcond hD hD_ge_one)
    (PaperLemma42KTermEstimate_of_conditions hcond hD hD_ge_one)
    u hu
