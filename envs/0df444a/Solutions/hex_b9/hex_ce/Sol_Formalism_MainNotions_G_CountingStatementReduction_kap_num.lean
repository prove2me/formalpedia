-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.kap_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:27:10.523221+00:00
-- url     : https://prove2.me/submissions/ec071b56-6bd6-4500-aea9-ed7d97a0c110

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_8b.hex_6b.Thm_Formalism_MainNotions_G_CountingStatementReduction_exp_le
import Theorems.hex_ef.hex_11.Thm_Formalism_MainNotions_G_CountingStatementReduction_block_size

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial Finset
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) (X : flipOneThree.Inst) (hCYb : 1 ≤ CYb) (hCE1 : 0 ≤ CE1)
    (hCE2 : 0 ≤ CE2) (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X) (LL : ChainLetters (2 * X.s + 1))
    (hLL : X.BlockLetters C0 CE1 CE2 LL) (n : ℕ) (hn : n ≤ X.r) (S : Set (Fin (2 * X.s + 1))) :
    N0 n * Nat.log X.p (2 * degIn LL.deg S + n - 1) ≤ ⌈kappaOneExponent X.p X.L.a X.r⌉₊ :=
  exp_le X.p X.L.a X.r n (degIn LL.deg S) hn
    (block_size C0 CYb Cde Ck CD Cb CE1 CE2 Cc X hCYb hCE1 hCE2 hH LL hLL S)
end Formalism.MainNotions.G.CountingStatementReduction
