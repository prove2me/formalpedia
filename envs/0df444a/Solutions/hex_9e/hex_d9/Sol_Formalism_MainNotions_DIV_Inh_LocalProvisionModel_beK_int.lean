-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.LocalProvisionModel.beK_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:01:40.458793+00:00
-- url     : https://prove2.me/submissions/75c5db05-3a58-451b-9a00-151b5207c333

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.MainNotions.ModuliIntegralCharts NumberField
open Formalism.MainNotions.DIV.Inh.LocalProvisionModel
variable (D : D7)
namespace Formalism.MainNotions.DIV.Inh.LocalProvisionModel
theorem _root_.solution (k : ℕ) (a b : Fin k → 𝓞 D.host.E) : ∃ z : ℤ, beK D k a b = z := by
  refine ⟨∑ i, Algebra.trace ℤ (𝓞 D.host.E) (a i * cjO D (b i)), ?_⟩
  rw [beK_apply, Int.cast_sum]
  rfl
end Formalism.MainNotions.DIV.Inh.LocalProvisionModel
