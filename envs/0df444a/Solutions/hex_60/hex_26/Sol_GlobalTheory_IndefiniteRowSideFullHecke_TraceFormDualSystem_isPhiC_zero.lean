-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.isPhiC_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:03.616129+00:00
-- url     : https://prove2.me/submissions/08e46d09-c3f9-45b0-bf47-bcc8e60c1ad7

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
import Theorems.hex_20.hex_75.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_pairing_eq_dualSystem
import Theorems.hex_3a.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_pairingValues_nonempty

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
theorem _root_.solution : IsPhiC (0 : balancedForms E Y) 0 := by
  have hz : ∀ l : Exponent E Y, pairing l (0 : balancedForms E Y) = 0 := by
    intro l
    obtain ⟨D⟩ := nonempty_dualSystem E Y
    rw [pairing_eq_dualSystem D]
    show (∑ j, ∑ k, (0 : balancedForms E Y).1 (l.form (D.y j) (D.y k) • D.e j) (D.e k)) / 2 = 0
    simp
  obtain ⟨_, l, -⟩ := pairingValues_nonempty (0 : balancedForms E Y)
  refine ⟨⟨l, hz l⟩, ?_⟩
  rintro _ ⟨l', rfl⟩
  exact (hz l').ge
end GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
