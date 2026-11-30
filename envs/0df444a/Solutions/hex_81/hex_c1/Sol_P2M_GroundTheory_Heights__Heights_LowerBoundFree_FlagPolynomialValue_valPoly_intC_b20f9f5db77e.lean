-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_valPoly_intC_b20f9f5db77e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:09:36.650681+00:00
-- url     : https://prove2.me/submissions/997390d8-ec50-42ca-9387-dd7dd4b1899b

import Mathlib
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_dd.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagPolyValue
import Theorems.hex_52.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_isValueAt_zero_f11da1d1d76a
import Theorems.hex_d3.hex_98.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_intCast_d9a03a96e525
import Theorems.hex_ec.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_intCast_7d5de349ae80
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagPolynomialValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagPolynomialValue
theorem _root_.solution (y : (Σ k, ι k) → Ω) (z : (Σ k, ι k) → ℂ) {σ : Type} (n : ℤ) :
    ValPoly y z (C (n : Ω) : MvPolynomial σ Ω) (C (n : ℂ)) := fun μ => by
  classical
  rw [coeff_C, coeff_C]
  split_ifs
  · exact isValueAt_intCast y z n
  · exact isValueAt_zero y z
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagPolynomialValue
