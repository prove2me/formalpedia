-- Prove2me | solution 3 for ProbabilityTheory.brownianCovMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:33:57.656878+00:00
-- url     : https://prove2.me/submissions/7b4dcc8f-1b5c-4427-ad57-9e4e35c7b9c8

import Definitions.hex_10.hex_d9.Def_BrownianMotion_Gaussian_ProjectiveLimit_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Pre-Brownian motion as a projective limit

-/


open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal

namespace L2

variable {ι : Type*} [Finite ι]
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/- In an `L2` space, the matrix of intersections of pairs of sets is positive semi-definite. -/

end L2

open ProbabilityTheory

variable {ι : Type*} {d : ℕ}
theorem solution {I : Finset ℝ≥0} (s t : I) :
    brownianCovMatrix I s t = min s.1 t.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold brownianCovMatrix; try unfold min; first | rfl | simp_all | ring | omega | grind | aesop)
