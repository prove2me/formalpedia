-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.inLow_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:48:43.985375+00:00
-- url     : https://prove2.me/submissions/cade0691-9805-4804-a510-b50817091ce2

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_44.hex_14.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_nat_A
import Theorems.hex_91.hex_7b.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_inLow_iff
import Theorems.hex_dc.hex_11.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_step_apply
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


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
include hx0
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution (rho : TL J nL r × Fin (r + K) → ℕ) (mo : TV n' (m + 1) →₀ ℕ)
    (h : rho (x0, c0) + 1 < lowP Fr p x0) :
    InLow Fr p hk nL rho mo ↔ InLow Fr p hk nL (Function.update rho (x0, c0) (rho (x0, c0) + 1))
      (mo + Finsupp.single (aVar Fr hk nL x0 c0) 1) := by
  rw [inLow_iff, inLow_iff]
  refine forall_congr' fun x => forall_congr' fun c => ?_
  rw [step_apply Fr hk nL hx0]
  by_cases hv : (x, c) = (x0, c0)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hv
    rw [h1, h2, if_pos rfl, Function.update_self]
    exact nat_A h
  · rw [if_neg hv, Function.update_of_ne hv, add_zero]
end Formalism.MainNotions.PairMembershipBlocks.Tr
