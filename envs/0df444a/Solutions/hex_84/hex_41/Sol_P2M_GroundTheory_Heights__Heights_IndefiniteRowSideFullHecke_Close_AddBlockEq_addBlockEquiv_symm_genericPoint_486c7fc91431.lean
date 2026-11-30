-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_symm_genericPoint_486c7fc91431
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:40:44.371755+00:00
-- url     : https://prove2.me/submissions/0eb5d0bc-ea6f-42b5-a404-291d1f1b4c8b

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap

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
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ mCoordIdeal mConeMap)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockEq
variable {P : ArithVariety n} (D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockEq
theorem _root_.solution : (toIndefiniteRowSideFullHecke (split_model_to_place_model D)).yPlus = D.yPlus := by
  funext v
  rcases v with ⟨_ | k, i⟩
  · exact RingEquiv.apply_symm_apply _ _
  · rfl
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockEq
