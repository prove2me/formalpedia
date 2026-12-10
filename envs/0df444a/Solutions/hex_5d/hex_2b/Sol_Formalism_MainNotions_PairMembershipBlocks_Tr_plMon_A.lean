-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.plMon_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T12:49:14.001613+00:00
-- url     : https://prove2.me/submissions/3311a246-4d01-4389-a6b5-53d8f51df55a

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_3a.hex_19.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_plMon_apply
import Theorems.hex_a2.hex_2f.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_div_A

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
    (h : rho (x0, c0) + 1 < lowP Fr p x0) (hL : InLow Fr p hk nL rho mo) :
    plMon Fr p hk nL (mo + Finsupp.single (aVar Fr hk nL x0 c0) 1) = plMon Fr p hk nL mo := by
  ext ⟨x, a⟩
  rw [plMon_apply, plMon_apply, div_A Fr p hk nL hx0 c0 rho mo h hL]
end Formalism.MainNotions.PairMembershipBlocks.Tr
