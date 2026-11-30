-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_genMatPol_eq_1daa0f85e307
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:09:40.122412+00:00
-- url     : https://prove2.me/submissions/e446a9c2-bc6b-4339-b3b3-80f7d38794ad

import Mathlib
import Definitions.hex_ad.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagRatioTrdeg
import Definitions.hex_62.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotAlgIndep
import Definitions.hex_ca.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotIdentity
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
theorem _root_.solution (F : Type) [Field F] (Ψ : Type) (n : ℕ) (τ : Ψ) :
    genMatPol F Ψ n τ = (genMat F n).map (rename fun p : Fin n × Fin n => (τ, p)).toRingHom := by
  ext a b
  simp [genMatPol, genMat]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
