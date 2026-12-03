-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Fib.sum_inv_card_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:10:23.867458+00:00
-- url     : https://prove2.me/submissions/a54c7a8f-cb1b-4748-8327-43a103d5fc43

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Fib
open MulAction
variable {G : Type*} [Group G]
namespace Formalism.MainNotions.Gaps.CC.Fib
theorem _root_.solution (H X : Type*) [Group H] [MulAction H X] [Finite H] [Finite X]
    [Fintype (orbitRel.Quotient H X)] :
    ∑ ω : orbitRel.Quotient H X, ((Nat.card (stabilizer H (Quotient.out ω)) : ℝ))⁻¹ =
      (Nat.card X : ℝ) / Nat.card H := by
  classical
  have hX : (Nat.card X : ℝ) =
      ∑ ω : orbitRel.Quotient H X, (Nat.card (orbit H (Quotient.out ω)) : ℝ) := by
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits H X), Nat.card_sigma]
    push_cast
    rfl
  rw [hX, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hmul := Subgroup.card_mul_index (stabilizer H (Quotient.out ω))
  rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq] at hmul
  have hs : (0 : ℝ) < Nat.card (stabilizer H (Quotient.out ω)) := by exact_mod_cast Nat.card_pos
  haveI : Nonempty (orbit H (Quotient.out ω)) := ⟨⟨_, mem_orbit_self _⟩⟩
  have ho : (0 : ℝ) < Nat.card (orbit H (Quotient.out ω)) := by exact_mod_cast Nat.card_pos
  rw [← hmul]
  push_cast
  field_simp
end Formalism.MainNotions.Gaps.CC.Fib
