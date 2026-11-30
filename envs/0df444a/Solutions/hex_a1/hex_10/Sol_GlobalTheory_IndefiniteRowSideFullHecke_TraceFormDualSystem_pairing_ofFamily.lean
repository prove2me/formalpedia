-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.pairing_ofFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:54:48.59745+00:00
-- url     : https://prove2.me/submissions/e112b439-5b53-4cd7-90eb-c68a9f02b658

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
import Theorems.hex_97.hex_3a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_DualSystem_pairing_of_sum
import Theorems.hex_06.hex_66.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_pairing_of_sum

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
variable [Module.Finite (𝓞 E) Y] [Module.Projective (𝓞 E) Y]
namespace GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
theorem _root_.solution (β : balancedForms E Y) {ι : Type} [Fintype ι] (x : ι → Y)
    (hx : ∀ y : Module.Dual (𝓞 E) Y, (∀ i, y (x i) = 0) → y = 0) :
    pairing (Exponent.ofFamily x hx) β = ∑ i, quad β (x i) := by
  simp only [quad]
  rw [pairing_of_sum _ β x x (fun _ _ => rfl), Finset.sum_div]
end GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
