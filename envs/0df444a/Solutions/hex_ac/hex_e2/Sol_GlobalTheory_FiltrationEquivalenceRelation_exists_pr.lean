-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.exists_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:07:39.502064+00:00
-- url     : https://prove2.me/submissions/4c8bf0d1-4769-452c-af01-b8b938be5c3d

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
theorem _root_.solution (S : Submodule ℂ V) [FiniteDimensional ℂ S] : ∃ π : Module.End ℂ V, IsPr π S := by
  haveI : CompleteSpace S := FiniteDimensional.complete ℂ S
  exact ⟨(S.starProjection : V →L[ℂ] V), fun x => S.starProjection_apply_mem x,
    fun x => S.sub_starProjection_mem_orthogonal x⟩
end GlobalTheory.FiltrationEquivalenceRelation
