-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.Fil_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:58:56.395518+00:00
-- url     : https://prove2.me/submissions/b8dd0ef0-4a1d-49e6-9923-f2e0713977c4

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution [FiniteDimensional ℂ U] (k : ℕ) : FiniteDimensional ℂ (Fil E U k) := by
  induction k with
  | zero => exact inferInstanceAs (FiniteDimensional ℂ (⊥ : Submodule ℂ V))
  | succ k ih =>
    exact inferInstanceAs (FiniteDimensional ℂ
      ↥(U ⊔ ⨆ β : Ix p q × Ix p q, (Fil E U k).map (Nc E β.1 β.2)))
end GlobalTheory.FiltrationEquivalenceRelation
