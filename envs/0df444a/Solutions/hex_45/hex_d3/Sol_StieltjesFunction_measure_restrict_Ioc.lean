-- Prove2me | solution 1 for StieltjesFunction.measure_restrict_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:52:23.994523+00:00
-- url     : https://prove2.me/submissions/41b0e2d3-8a01-4dd7-92de-6e5bdec508a5

import Definitions.hex_04.hex_36.Def_SourceProof_aa00b98129f19552c556d786
import Definitions.hex_1f.hex_03.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F000
import Definitions.hex_de.hex_66.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F001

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

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι] [SecondCountableTopology ι]

theorem solution (f : StieltjesFunction ι) (hab : a < b) :
    (f.restrict (Ioc a b)).measure univ = ENNReal.ofReal (f b - f a) := by
  first
  | exact Prove2MeSourceProof.h_aa00b98129f19552c556d786
  | apply Prove2MeSourceProof.h_aa00b98129f19552c556d786 <;> assumption
