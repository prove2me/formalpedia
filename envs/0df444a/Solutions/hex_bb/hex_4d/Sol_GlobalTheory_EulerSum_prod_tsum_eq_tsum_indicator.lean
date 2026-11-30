-- Prove2me | solution 1 for GlobalTheory.EulerSum.prod_tsum_eq_tsum_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:46:04.844576+00:00
-- url     : https://prove2.me/submissions/820c34db-b95b-4070-87e7-986eb7342cfb

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
import Theorems.hex_85.hex_1f.Thm_GlobalTheory_EulerSum_tsum_indicator_support_subset
import Theorems.hex_63.hex_98.Thm_GlobalTheory_hasSum_pi_prod_of_summable_norm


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
theorem _root_.solution (f : I → X → ℂ) (hf0 : ∀ v, f v 0 = 1)
    (hv : ∀ v, Summable fun x => ‖f v x‖) (S : Finset I) :
    ∏ v ∈ S, ∑' x, f v x =
      ∑' l : I →₀ X, ({l : I →₀ X | l.support ⊆ S}.indicator (fun l => l.prod f) l) := by
  classical
  rw [tsum_indicator_support_subset f hf0 S,
    (GlobalTheory.hasSum_pi_prod_of_summable_norm S (fun _ => X) (fun i x => f i x)
      (fun i => hv i)).tsum_eq,
    Finset.prod_coe_sort S (fun v => ∑' x, f v x)]
end GlobalTheory.EulerSum
