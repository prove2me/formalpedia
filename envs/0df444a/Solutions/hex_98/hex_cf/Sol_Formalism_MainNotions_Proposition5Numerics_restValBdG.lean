-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.restValBdG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:03:02.135363+00:00
-- url     : https://prove2.me/submissions/4fdc58f8-7873-4d28-b250-50754e26bad5

import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
import Definitions.hex_2e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembVB
import Theorems.hex_71.hex_7f.Thm_Formalism_MainNotions_Proposition5Numerics_valBd_of
import Theorems.hex_e2.hex_f4.Thm_Formalism_MainNotions_Proposition5Numerics_suppOK_of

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution : RestValBdG := by
  intro p _ n' r K _ _ _ O _ _ _ _ Fr TT L₁ L₂ N₁ G' deg d Y cP hM J _ Dt dPl dNo ka rho No Go hH
  exact ⟨valBd_of p O Fr TT L₁ L₂ N₁ G' deg d Y cP Dt dPl dNo ka rho No Go hM hH,
    suppOK_of p O Fr TT L₁ L₂ N₁ G' deg d Y cP Dt dPl dNo ka rho No Go hM hH⟩
end Formalism.MainNotions.Proposition5Numerics
