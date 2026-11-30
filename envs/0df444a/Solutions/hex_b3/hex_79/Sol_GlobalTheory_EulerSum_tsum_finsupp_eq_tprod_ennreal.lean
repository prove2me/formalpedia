-- Prove2me | solution 1 for GlobalTheory.EulerSum.tsum_finsupp_eq_tprod_ennreal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:32:06.764383+00:00
-- url     : https://prove2.me/submissions/259ffa45-e906-4fb2-acf8-96e17576ba56

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
import Theorems.hex_15.hex_03.Thm_GlobalTheory_EulerSum_hasProd_tsum_finsupp_ennreal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.EulerSum
variable {I X : Type} [Zero X]
namespace GlobalTheory.EulerSum
theorem _root_.solution (f : I → X → ℝ≥0∞) (hf0 : ∀ v, f v 0 = 1) :
    ∑' l : I →₀ X, l.prod f = ∏' v, ∑' x, f v x :=
  (hasProd_tsum_finsupp_ennreal f hf0).tprod_eq.symm
end GlobalTheory.EulerSum
