-- Prove2me | solution 1 for ProbabilityTheory.hasLaw_preBrownian_eval
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:37:09.140637+00:00
-- url     : https://prove2.me/submissions/af40876e-b057-4bcf-a982-3ef9db05dae2

import Theorems.hex_c4.hex_e9.Thm_ProbabilityTheory_hasLaw_restrict_preBrownian
import Theorems.hex_4f.hex_04.Thm_ProbabilityTheory_isPreBrownianReal_preBrownian
import Definitions.hex_45.hex_7a.Def_BrownianMotion_Gaussian_BrownianMotion_F002_BM8fd8dc52
import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/


open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

open ProbabilityTheory

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

-- for blueprint

theorem solution (t : ℝ≥0) :
    HasLaw (preBrownian t) (gaussianReal 0 t) gaussianLimit :=
  isPreBrownianReal_preBrownian.hasLaw_eval t
-- for blueprint
