-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restTM_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:48:25.203614+00:00
-- url     : https://prove2.me/submissions/c62b4a4d-d01e-4ee7-a348-c09b6cd538d8

import Definitions.hex_02.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestTMHypOf
import Definitions.hex_ab.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestTMExists
import Theorems.hex_86.hex_1c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restTMHyp_of
import Theorems.hex_b1.hex_74.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restTM_of_rests


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst) {CYb Cde Ck CD Cb Cc : ℝ} (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X)
    (D : Formalism.BasicNotions.D7) (hM : ∀ XM : flipOneThree.InstM, ModelLatticeRank D XM) (hF : RestFree C0 CE1 CE2 X)
    (hS : RestTMSize C0 CE1 CE2 X) (hE : RestTMEps C0 CE1 CE2 X 1) : RestTM C0 CE1 CE2 X 1 :=
  restTM_of_rests D hM hF (restTMHyp_of hH hS) hE
end Formalism.MainNotions.G.SymmetricFormBlocks
