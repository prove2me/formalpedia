-- Prove2me | solution 2 for Formalism.MainNotions.ModuliIntegralCharts.H1.PartialDerivativeExponent.mem_subV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:48.483771+00:00
-- url     : https://prove2.me/submissions/44a2f08e-7235-497f-acb4-520ab8791497

import Mathlib
import Definitions.hex_9e.hex_0d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PartialDerivativeExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.PartialDerivativeExponent
open MvPowerSeries
variable {σ : Type}
variable {k : Type} [CommRing k]
theorem solution (V : Set σ) (f : MvPowerSeries σ k) : f ∈ subV k V ↔ OnV V f := by 
  exact Iff.rfl
