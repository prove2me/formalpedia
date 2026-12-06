-- Prove2me | solution 2 for GlobalTheory.SplitTorus.bJ_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:22:34.386725+00:00
-- url     : https://prove2.me/submissions/65b18b18-4fb6-460e-bba2-892b5cb51ee7

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.SplitTorus
theorem _root_.solution {M K : Matrix (Fin n) (Fin n) ℂ} (hJM : Jm ε * M = Kᴴ * Jm ε) (u y : Fin n → ℂ) :
    bJ ε u (M *ᵥ y) = bJ ε (K *ᵥ u) y := by
  rw [bJ, bJ, mulVec_mulVec, hJM, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
end GlobalTheory.SplitTorus
