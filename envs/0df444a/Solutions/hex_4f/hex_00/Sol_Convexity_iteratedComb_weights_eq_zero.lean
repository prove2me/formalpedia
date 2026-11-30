-- Prove2me | solution 1 for Convexity.iteratedComb_weights_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:04:05.943942+00:00
-- url     : https://prove2.me/submissions/2284b8a2-bcc8-444b-b0df-63d7d3c4cd58

import Definitions.hex_da.hex_fb.Def_SourceProof_d4383b93b5184835b3bdcdf9
import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000


/-
# Lemmas on StdSimplex
-/


variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

open Convexity

open StdSimplex


theorem solution {cw : ℕ → ℕ → StdSimplex R ℕ}
    (hcw : ∀ k n, ∀ m < n, (cw k n).weights m = 0) (k : ℕ) :
    ∀ n, ∀ m < n, (iteratedComb cw k n).weights m = 0 := by
  first
  | exact Prove2MeSourceProof.h_d4383b93b5184835b3bdcdf9
  | apply Prove2MeSourceProof.h_d4383b93b5184835b3bdcdf9 <;> assumption
