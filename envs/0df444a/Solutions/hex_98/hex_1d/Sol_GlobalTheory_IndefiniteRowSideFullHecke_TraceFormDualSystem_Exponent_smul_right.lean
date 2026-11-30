-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.Exponent.smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:59:14.608931+00:00
-- url     : https://prove2.me/submissions/2872bdfd-caa0-4f9d-b9e8-ae36770d5a1c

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
namespace GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
namespace Exponent
theorem _root_.solution (l : Exponent E Y) (a : 𝓞 E) (y y' : Module.Dual (𝓞 E) Y) :
    l.form y (a • y') = bar E a * l.form y y' := by
  have hmul : ∀ b c : 𝓞 E, bar E (b * c) = bar E b * bar E c := fun b c =>
    map_mul (IsCMField.ringOfIntegersComplexConj E) b c
  rw [l.hermitian (a • y') y, l.smul_left, l.hermitian y y', hmul, bar_bar]
end Exponent
end GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
