-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_C_5dbf76de93e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:33:57.660822+00:00
-- url     : https://prove2.me/submissions/75b136d5-3940-4bff-8f50-6cd87f505829

import Mathlib
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_59.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtValue
import Theorems.hex_db.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_isValueAt_zero_927c2748b094
import Theorems.hex_8c.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_zero_4d4e53901f14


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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
variable {σ : Type}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
theorem _root_.solution {a : Ω} {v : ℂ} (h : IsValueAt y a z v) :
    ValPoly y z (C a : MvPolynomial σ Ω) (C v) := by
  classical
  intro μ
  rw [coeff_C, coeff_C]
  split_ifs
  · exact h
  · exact isValueAt_zero y z
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
