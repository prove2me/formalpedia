-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.lev_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T15:18:06.866987+00:00
-- url     : https://prove2.me/submissions/47f9a2a4-3bd1-4725-939d-9aae7d17f1c3

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_ee.hex_51.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_inBlock_iff
import Theorems.hex_68.hex_30.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_inLow_A
import Theorems.hex_5d.hex_2b.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_plMon_A
import Theorems.hex_fa.hex_e2.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_noMon_A
import Theorems.hex_32.hex_82.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_levImg_monomial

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
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
  {x0 : TL J nL r} (hx0 : ∀ x', posOf n' (posTL Fr x') = posOf n' (posTL Fr x0) → x' = x0)
include hx0
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution (c0 : Fin (r + K)) (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ)
    (h : rho (x0, c0) + 1 < lowP Fr p x0) (mo : TV n' (m + 1) →₀ ℕ) (c : KK O) :
    levImg Fr p hk nL (Function.update rho (x0, c0) (rho (x0, c0) + 1)) dPl dNo
        (monomial (mo + Finsupp.single (aVar Fr hk nL x0 c0) 1) c) =
      levImg Fr p hk nL rho dPl dNo (monomial mo c) := by
  rw [levImg_monomial, levImg_monomial]
  have hiff := inLow_A Fr p hk nL hx0 c0 rho mo h
  by_cases hL : InLow Fr p hk nL rho mo
  · have hpl := plMon_A Fr p hk nL hx0 c0 rho mo h hL
    have hno := noMon_A Fr p hk nL hx0 c0 rho mo h hL
    have hB : InBlock Fr p hk nL dPl dNo (mo + Finsupp.single (aVar Fr hk nL x0 c0) 1) ↔
        InBlock Fr p hk nL dPl dNo mo := by
      rw [inBlock_iff, inBlock_iff, hpl, hno]
    by_cases hBl : InBlock Fr p hk nL dPl dNo mo
    · rw [if_pos ⟨hiff.1 hL, hB.2 hBl⟩, if_pos ⟨hL, hBl⟩, hpl, hno]
    · rw [if_neg (fun hh => hBl (hB.1 hh.2)), if_neg (fun hh => hBl hh.2)]
  · rw [if_neg (fun hh => hL (hiff.2 hh.1)), if_neg (fun hh => hL hh.1)]
end Formalism.MainNotions.PairMembershipBlocks.Tr
