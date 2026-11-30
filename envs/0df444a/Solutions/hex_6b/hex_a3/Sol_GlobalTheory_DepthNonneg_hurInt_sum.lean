-- Prove2me | solution 1 for GlobalTheory.DepthNonneg.hurInt_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:23:02.689552+00:00
-- url     : https://prove2.me/submissions/fbb53c02-035f-4e0c-a691-f646e3db2739

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthNonneg
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
namespace GlobalTheory.DepthNonneg
theorem _root_.solution {σ ι : Type} (s : Finset ι) {g : ι → MvPowerSeries σ C}
    (hg : ∀ i ∈ s, HurInt v (g i)) : HurInt v (∑ i ∈ s, g i) := by
  intro α
  rw [map_sum, Finset.mul_sum]
  exact Subring.sum_mem _ fun i hi => hg i hi α
end GlobalTheory.DepthNonneg
