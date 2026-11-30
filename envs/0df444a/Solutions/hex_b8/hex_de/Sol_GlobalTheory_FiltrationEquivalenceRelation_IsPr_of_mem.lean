-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.IsPr.of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:55:25.584638+00:00
-- url     : https://prove2.me/submissions/ef7d5ebe-d6c9-4684-a99b-4e98bc4b3592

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
variable {E : Ix p q → Ix p q → Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
namespace IsPr
theorem _root_.solution {π : Module.End ℂ V} {S : Submodule ℂ V} (h : IsPr π S) {x : V} (hx : x ∈ S) :
    π x = x := by
  have h1 : x - π x ∈ S := S.sub_mem hx (h.1 x)
  have h2 := (Submodule.mem_orthogonal _ _).mp (h.2 x) _ h1
  rw [inner_self_eq_zero, sub_eq_zero] at h2
  exact h2.symm
end IsPr
end GlobalTheory.FiltrationEquivalenceRelation
