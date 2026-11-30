-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_latticeIdeal_oneBlockForms_dd26453c3fed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:43:48.95864+00:00
-- url     : https://prove2.me/submissions/54edbe74-a5b9-4e98-b976-ad995de3b2d4

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_8b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin
import Theorems.hex_aa.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_latticeMap_oneBlockForms_69750d3afec2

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
open MvPolynomial NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (mConeMap mCoordIdeal mcPts)
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
variable {K : Type} [Field K] [NumberField K] {e r : ℕ}
omit [NumberField K]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
theorem _root_.solution (om : Module.Basis (Fin (e + 1)) ℤ (𝓞 K)) :
    latticeIdeal (oneBlockForms (r := r) om) = Heights.oneBlockIdeal om := by
  rw [latticeIdeal, Heights.oneBlockIdeal, latticeMap_oneBlockForms]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
