-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:51:27.121448+00:00
-- url     : https://prove2.me/submissions/cbc0bdf9-6c5d-423a-8392-1024e6c1af95

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.CovariantDegrees
variable {Fd : Type} [Field Fd] {N m k : ℕ}
open Classical
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (f : Fin N → ℤ) (i : Fin N) (S0 S1 : Set (Fin N)) (h1 : ∀ l, l ∈ S1 ↔ l ∈ S0 ∨ l = i)
    (h0 : i ∉ S0) : (∑ l, if l ∈ S1 then f l else 0) - (∑ l, if l ∈ S0 then f l else 0) = f i := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [if_pos ((h1 i).mpr (Or.inr rfl)), if_neg h0, sub_zero]
  · intro l _ hl
    by_cases h : l ∈ S0
    · rw [if_pos ((h1 l).mpr (Or.inl h)), if_pos h, sub_self]
    · rw [if_neg (fun h' => ((h1 l).mp h').elim h hl), if_neg h, sub_self]
  · intro h; exact absurd (Finset.mem_univ i) h
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
