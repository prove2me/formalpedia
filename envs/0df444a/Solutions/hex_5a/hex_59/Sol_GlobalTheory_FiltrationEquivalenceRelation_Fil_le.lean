-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.Fil_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:54:22.2237+00:00
-- url     : https://prove2.me/submissions/99478d59-2855-4721-8830-14292fb99c92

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
theorem _root_.solution {k : ℕ} {S : Submodule ℂ V} (h1 : U ≤ S)
    (h2 : ∀ a b, ∀ x ∈ Fil E U k, Nc E a b x ∈ S) : Fil E U (k + 1) ≤ S :=
  sup_le h1 (iSup_le fun β => Submodule.map_le_iff_le_comap.mpr fun x hx => h2 β.1 β.2 x hx)
end GlobalTheory.FiltrationEquivalenceRelation
