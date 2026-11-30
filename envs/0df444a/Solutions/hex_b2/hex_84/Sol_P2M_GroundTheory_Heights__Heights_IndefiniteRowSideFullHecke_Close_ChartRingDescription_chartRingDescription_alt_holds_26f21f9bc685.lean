-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartRingDescription_chartRingDescription_alt_holds_26f21f9bc685
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:20:16.024755+00:00
-- url     : https://prove2.me/submissions/5dd71844-b4d3-4ca5-acbd-7be8f0ec3a5e

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_c0.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartPowNeZero
import Definitions.hex_87.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartRingDescriptionAltHolds
import Theorems.hex_77.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockData_chartRingZ_chartPlus_eq_e5abf9dfefff
import Theorems.hex_9e.hex_68.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockData_adjoin___div_eq_adjoin_inv_2d29cf49ac92

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace ChartRingDescription
theorem _root_.solution : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.ChartRingDescription.Statement := by
  intro ι _ _ n P D c hc j
  exact ⟨D.chartRingZ_chartPlus_eq hc j,
    (D.chartRingZ_chartPlus_eq hc j).trans (D.adjoin_ξ_div_eq_adjoin_inv hc j)⟩
end ChartRingDescription
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
