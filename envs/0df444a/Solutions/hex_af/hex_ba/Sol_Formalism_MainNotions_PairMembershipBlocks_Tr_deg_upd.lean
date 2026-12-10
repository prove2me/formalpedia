-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.deg_upd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:12:16.435831+00:00
-- url     : https://prove2.me/submissions/f24d91db-4ce8-41ac-b4e3-6ad2967acd9d

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Tr
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
variable {x0 : TL J nL r} (hx0 : ∀ x', posOf n' (posTL Fr x') = posOf n' (posTL Fr x0) → x' = x0)
  (c0 : Fin (r + K))
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution {ι : Type} [DecidableEq ι] (S d : ι → ℕ) (x0 : ι) :
    (∀ x, S x = d x) ↔ ∀ x, (S x + if x = x0 then 1 else 0) = Function.update d x0 (d x0 + 1) x := by
  refine forall_congr' fun x => ?_
  by_cases h : x = x0
  · subst h
    rw [if_pos rfl, Function.update_self]
    omega
  · rw [if_neg h, Function.update_of_ne h, add_zero]
end Formalism.MainNotions.PairMembershipBlocks.Tr
