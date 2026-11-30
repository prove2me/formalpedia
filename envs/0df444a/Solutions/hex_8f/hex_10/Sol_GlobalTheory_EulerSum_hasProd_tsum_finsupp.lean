-- Prove2me | solution 1 for GlobalTheory.EulerSum.hasProd_tsum_finsupp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:41:12.750491+00:00
-- url     : https://prove2.me/submissions/fba40092-c803-4cb7-ac99-a920fa1692bf

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
import Theorems.hex_bb.hex_4d.Thm_GlobalTheory_EulerSum_prod_tsum_eq_tsum_indicator
import Theorems.hex_98.hex_57.Thm_GlobalTheory_EulerSum_summable_norm_local
import Theorems.hex_2b.hex_87.Thm_GlobalTheory_EulerSum_summable_norm_finsupp_prod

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
    (hsum : Summable fun p : I × {x : X // x ≠ 0} => ‖f p.1 p.2‖) :
    HasProd (fun v => ∑' x, f v x) (∑' l : I →₀ X, l.prod f) := by
  classical
  have hN := summable_norm_finsupp_prod f hf0 hsum
  have key : (fun S : Finset I => ∏ v ∈ S, ∑' x, f v x) = fun S =>
      ∑' l : I →₀ X, ({l : I →₀ X | l.support ⊆ S}.indicator (fun l => l.prod f) l) :=
    funext (prod_tsum_eq_tsum_indicator f hf0 (summable_norm_local f hsum))
  show Tendsto (fun S : Finset I => ∏ v ∈ S, ∑' x, f v x) atTop _
  rw [key]
  refine tendsto_tsum_of_dominated_convergence (bound := fun l : I →₀ X => ‖l.prod f‖) hN
    (fun l => ?_) (Eventually.of_forall fun S l => norm_indicator_le_norm_self _ _)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop l.support] with S hS
  exact (Set.indicator_of_mem (show l ∈ {l : I →₀ X | l.support ⊆ S} from hS)
    (fun l : I →₀ X => l.prod f)).symm
end GlobalTheory.EulerSum
