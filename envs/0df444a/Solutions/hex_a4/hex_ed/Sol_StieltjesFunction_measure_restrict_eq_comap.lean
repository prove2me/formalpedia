-- Prove2me | solution 1 for StieltjesFunction.measure_restrict_eq_comap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:52:24.377869+00:00
-- url     : https://prove2.me/submissions/3dd3370f-ca97-4d1e-9ba0-597758809d78

import Definitions.hex_88.hex_b1.Def_SourceProof_e80d11a15723259964e769e2
import Definitions.hex_54.hex_c1.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F002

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

theorem solution (f : StieltjesFunction ι) (a b : ι) :
    (f.restrict (Ioc a b)).measure = f.measure.comap Subtype.val := by
  first
  | exact Prove2MeSourceProof.h_e80d11a15723259964e769e2
  | apply Prove2MeSourceProof.h_e80d11a15723259964e769e2 <;> assumption
