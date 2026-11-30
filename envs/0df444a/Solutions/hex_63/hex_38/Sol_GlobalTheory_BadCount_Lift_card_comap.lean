-- Prove2me | solution 1 for GlobalTheory.BadCount.Lift.card_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:50:20.535832+00:00
-- url     : https://prove2.me/submissions/8478a6e1-ce2e-4a52-aede-c0fa7dcced02

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_f8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCharacterEigenspaceInfKerLeStatement
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenInfKerLeOfSemidirectSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount GlobalTheory.BadCount.Lift
open scoped Classical
variable {G Γ : Type} [Group G] [Group Γ]
variable [Fintype Γ]
namespace GlobalTheory.BadCount.Lift
theorem _root_.solution {π : Γ →* G} {ι : G →* Γ} (h : IsSplit π ι) (P : Subgroup G) :
    Nat.card (P.comap π) = Nat.card P * Nat.card π.ker := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (comapEquiv h P)).symm
end GlobalTheory.BadCount.Lift
