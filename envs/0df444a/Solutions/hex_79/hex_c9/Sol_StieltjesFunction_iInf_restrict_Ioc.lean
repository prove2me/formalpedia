-- Prove2me | solution 1 for StieltjesFunction.iInf_restrict_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:51:34.845051+00:00
-- url     : https://prove2.me/submissions/af862692-9003-44ab-b580-9144f957ee38

import Definitions.hex_a8.hex_26.Def_SourceProof_8c7a5f493961d4d1fc1b925d
import Definitions.hex_1f.hex_03.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F000

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-! # The Keneral Associated with a Process

-/


open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal

variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}



variable [OrderTopology ι] [DenselyOrdered ι]

theorem solution (f : StieltjesFunction ι) (hab : a < b) :
    ⨅ i, (f.restrict (Ioc a b)) i = f a := by
  first
  | exact Prove2MeSourceProof.h_8c7a5f493961d4d1fc1b925d
  | apply Prove2MeSourceProof.h_8c7a5f493961d4d1fc1b925d <;> assumption
