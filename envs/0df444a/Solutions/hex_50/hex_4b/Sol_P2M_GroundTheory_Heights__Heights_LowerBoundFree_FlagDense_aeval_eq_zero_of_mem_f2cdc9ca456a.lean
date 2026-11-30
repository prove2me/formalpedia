-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_aeval_eq_zero_of_mem_f2cdc9ca456a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:44:53.640128+00:00
-- url     : https://prove2.me/submissions/dab98244-f8a2-4e6c-9e64-418bc7dee4a7

import Mathlib
import Definitions.hex_23.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLine
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
import Definitions.hex_ba.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineTer
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_0b.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_MCoordIdealGenericPointEq
import Definitions.hex_8f.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagDense
import Theorems.hex_9c.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_mConeMap_of_isMultiHomog_42bb4e513f85
import Theorems.hex_05.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mConeMap_of_isMultiHomog_507fb917434b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
theorem _root_.solution {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) (hm : g ∈ mCoordIdeal y) :
    aeval y g = 0 := by
  have h0 : mConeMap y g = 0 := hm
  rw [mConeMap_of_isMultiHomog y hg] at h0
  have hX : (∏ k, (MvPolynomial.X k : MvPolynomial K Ω) ^ d k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (X_ne_zero k)
  exact C_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hX)
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
