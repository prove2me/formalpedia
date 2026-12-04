-- Prove2me | solution 1 for GlobalTheory.Fc.LgModel.largeBaseProperty_of_isAlgebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:39:37.611765+00:00
-- url     : https://prove2.me/submissions/8c771f00-77d0-4031-bfa5-8354318d1428

import Mathlib
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_7a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotLargeBaseConditionDisjoint
import Theorems.hex_04.hex_51.Thm_GlobalTheory_Fc_LgModel_ev_all
import Theorems.hex_f9.hex_a7.Thm_GlobalTheory_Fc_LgModel_largeBaseProperty_of_eventually

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.LgModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
variable {KP : ∀ B : Base, Fr B.toPre → Prop} {Q Q' R : V4.Slot} {Bd : BdT} {Lk : LkT Bd}
namespace GlobalTheory.Fc.LgModel
theorem _root_.solution (S₁ S₂ : Ctx → Finset ℂ) (P : Ctx → Finset ℕ) (A : Ctx → ℕ → Finset ℕ)
    (h₁ : ∀ K, ∀ z ∈ S₁ K, IsAlgebraic ℚ z) (h₂ : ∀ K, ∀ z ∈ S₂ K, IsAlgebraic ℚ z) :
    LargeBaseCondition KP Q fun K X _ T _ => Has₂ X.B (S₁ K) (S₂ K) ∧ P K ⊆ T.pl ∧ T.Avoids (A K) :=
  largeBaseProperty_of_eventually (p := fun K B _ T => Has₂ B (S₁ K) (S₂ K) ∧ P K ⊆ T.pl ∧ T.Avoids (A K))
    (ev_all fun K => ⟨fun _ _ _ => S₁ K, fun _ _ _ _ => P K, fun _ _ _ _ => A K, fun _ _ _ _ _ => S₂ K,
      fun _ _ _ => h₁ K, fun _ _ _ _ _ => h₂ K, fun _ _ _ _ a b c => ⟨a, b, c⟩⟩)
end GlobalTheory.Fc.LgModel
