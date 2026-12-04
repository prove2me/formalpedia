-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.countBelow_zero_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:32:36.491183+00:00
-- url     : https://prove2.me/submissions/357cd4b1-75a9-42fe-b420-00f0d1e74fb4

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)
variable [IsDiscreteValuationRing O]
namespace Formalism.IndefR.Fin.HCount
theorem _root_.solution {K : Type} [Field K] (A : Submodule K (Fin 0 → K)) (j : ℕ) :
    Formalism.G0.countBelow A j = if j = 0 then 1 else 0 := by
  unfold Formalism.G0.countBelow
  have hfr : ∀ U : Submodule K (Fin 0 → K), finrank K U = 0 := fun U => by
    have := Submodule.finrank_le U
    rw [Module.finrank_fin_fun] at this
    omega
  have : Subsingleton (Submodule K (Fin 0 → K)) := (Submodule.subsingleton_iff K).2 inferInstance
  split_ifs with hj
  · subst hj
    have : Unique {U : Submodule K (Fin 0 → K) // U ≤ A ∧ finrank K U = 0} :=
      ⟨⟨⟨⊥, bot_le, hfr ⊥⟩⟩, fun U => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Nat.card_unique
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun U => hj (by have h1 := U.2.2; have h2 := hfr U.1; omega)⟩
end Formalism.IndefR.Fin.HCount
