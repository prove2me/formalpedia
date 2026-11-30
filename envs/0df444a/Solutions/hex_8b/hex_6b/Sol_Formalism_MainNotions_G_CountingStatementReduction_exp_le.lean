-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.exp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:08:45.973836+00:00
-- url     : https://prove2.me/submissions/c14c8efb-3c40-4ae1-95ab-200ef1c5d91b

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_f5.hex_36.Thm_Formalism_InvariantFactorPaths_PW_kapC_le_real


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
theorem _root_.solution (p a r n d : ℕ) [Fact p.Prime] (hn : n ≤ r) (h : 2 * d + r ≤ p ^ 2 * (8 * a + r) ^ 2) :
    N0 n * Nat.log p (2 * d + n - 1) ≤ ⌈kappaOneExponent p a r⌉₊ := by
  have h1 : (Formalism.InvariantFactorPaths.PW.kapC p r (2 * d) : ℝ) ≤ (r : ℝ) ^ 2 * Formalism.GM.lgV2 p a r :=
    Formalism.InvariantFactorPaths.PW.kapC_le_real p r (2 * d) a h
  have h2 : N0 n * Nat.log p (2 * d + n - 1) ≤ Formalism.InvariantFactorPaths.PW.kapC p r (2 * d) := by
    unfold Formalism.InvariantFactorPaths.PW.kapC N0
    rw [← Nat.choose_two_right]
    exact Nat.mul_le_mul (Nat.choose_le_choose 2 hn) (Nat.log_mono_right (by omega))
  have h3 : ((N0 n * Nat.log p (2 * d + n - 1) : ℕ) : ℝ) ≤ kappaOneExponent p a r :=
    le_trans (by exact_mod_cast h2) h1
  exact_mod_cast h3.trans (Nat.le_ceil _)
end Formalism.MainNotions.G.CountingStatementReduction
