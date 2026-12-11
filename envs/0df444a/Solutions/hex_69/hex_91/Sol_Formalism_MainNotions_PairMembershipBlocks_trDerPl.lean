-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.trDerPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:36.407168+00:00
-- url     : https://prove2.me/submissions/35d7c865-5f71-41ff-933c-2cbe5d4b1f78

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_fc.hex_28.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_plVar_eq
import Theorems.hex_69.hex_d6.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_levImg_empty
import Theorems.hex_a3.hex_bf.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_der_A_pl
import Theorems.hex_c3.hex_da.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_der_B_pl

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
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
namespace _root_.Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution : TrDerPl := by
  intro p _ n' r K m _ O _ _ hk Fr J _ nL x0 hx0 a rho dPl dNo F
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [plVar_eq]
  rcases lt_trichotomy (rho (x0, Fin.castAdd K a) + 1) (lowP Fr p x0) with h | h | h
  · refine ⟨((rho (x0, Fin.castAdd K a) + 1 : ℕ) : KK O), ((lowP Fr p x0 : ℕ) : KK O), 0,
      Function.update rho (x0, Fin.castAdd K a) (rho (x0, Fin.castAdd K a) + 1), rho, ?_⟩
    rw [der_A_pl Fr p hk nL hx0 a rho dPl dNo h F, zero_smul, add_zero]
  · refine ⟨0, 0, ((lowP Fr p x0 : ℕ) : KK O), rho, Function.update rho (x0, Fin.castAdd K a) 0, ?_⟩
    rw [der_B_pl Fr p hk nL hx0 a rho dPl dNo h F, zero_smul, zero_smul, zero_add, zero_add]
  · refine ⟨0, 0, 0, rho, rho, ?_⟩
    rw [levImg_empty Fr p hk nL hp rho dPl dNo x0 (Fin.castAdd K a) (by omega), zero_smul, zero_smul, zero_smul, add_zero,
      add_zero]
end _root_.Formalism.MainNotions.PairMembershipBlocks
end Formalism.MainNotions.PairMembershipBlocks.Tr
