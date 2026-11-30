-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.final_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:08:55.070322+00:00
-- url     : https://prove2.me/submissions/e9285bd8-7a17-4a31-a0a5-750e20da7aa6

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction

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
theorem _root_.solution (a m s p : ℝ) (ha : 1 ≤ a) (hm : 4 ≤ m) (hs0 : 0 ≤ s) (hs : 2 * s + 2 ≤ m) (hp : (m + 1) ^ 2 ≤ p) :
    2 * ((2 * s + 1) * (2 * a + s * (a / 10) + 2 * (2 * a) * s + a / 10)) + m ≤ p ^ 2 * (8 * a + m) ^ 2 := by
  have h1 : 2 * a + s * (a / 10) + 2 * (2 * a) * s + a / 10 ≤ a * (3 * m) := by nlinarith
  have h2 : (2 * s + 1) * (2 * a + s * (a / 10) + 2 * (2 * a) * s + a / 10) ≤ m * (a * (3 * m)) := by
    apply mul_le_mul (by linarith) h1 (by positivity) (by linarith)
  have h3 : m ≤ m ^ 2 * a := by nlinarith
  have h4 : m ^ 2 ≤ p := by nlinarith
  have h5 : (1 : ℝ) ≤ p := by nlinarith
  have h6 : m ^ 2 ≤ p ^ 2 := by nlinarith
  have h7 : 64 * a ≤ (8 * a + m) ^ 2 := by nlinarith
  have h8 : m ^ 2 * (64 * a) ≤ p ^ 2 * (8 * a + m) ^ 2 := mul_le_mul h6 h7 (by positivity) (by positivity)
  nlinarith
end Formalism.MainNotions.G.CountingStatementReduction
