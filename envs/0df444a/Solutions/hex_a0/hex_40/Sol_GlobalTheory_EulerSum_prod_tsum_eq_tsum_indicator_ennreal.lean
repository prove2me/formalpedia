-- Prove2me | solution 1 for GlobalTheory.EulerSum.prod_tsum_eq_tsum_indicator_ennreal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:36:56.860088+00:00
-- url     : https://prove2.me/submissions/29d9cf01-6257-44c8-8a4b-b62291ff8da5

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
import Theorems.hex_85.hex_1f.Thm_GlobalTheory_EulerSum_tsum_indicator_support_subset
import Theorems.hex_4b.hex_53.Thm_P2M_GlobalTheory_VolBoxMajorant_tsum_pi_prod_ennreal__192cf47d4d03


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
theorem _root_.solution (f : I → X → ℝ≥0∞) (hf0 : ∀ v, f v 0 = 1)
    (S : Finset I) :
    ∏ v ∈ S, ∑' x, f v x =
      ∑' l : I →₀ X, ({l : I →₀ X | l.support ⊆ S}.indicator (fun l => l.prod f) l) := by
  rw [tsum_indicator_support_subset f hf0 S,
    GlobalTheory.VolBoxMajorant.tsum_pi_prod_ennreal' (fun (i : S) x => f i x),
    Finset.prod_coe_sort S (fun v => ∑' x, f v x)]
end GlobalTheory.EulerSum
