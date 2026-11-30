-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.DualSystem.dual_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:42:07.627301+00:00
-- url     : https://prove2.me/submissions/dc5ea857-4618-49ec-b7e5-7acb79df190b

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
variable (Y : Type) [AddCommGroup Y] [Module (𝓞 E) Y]
variable {E Y}
variable (E Y)
variable {E Y}
variable (E Y)
variable {E Y}
namespace GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
namespace DualSystem
theorem _root_.solution (D : DualSystem E Y) (y : Module.Dual (𝓞 E) Y) :
    y = ∑ j, y (D.e j) • D.y j := by
  refine LinearMap.ext fun x => ?_
  conv_lhs => rw [← D.expand x]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
end DualSystem
end GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
