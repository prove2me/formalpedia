-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_trdeg_adjoin_eq_8f9df9adb88f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:38:05.065425+00:00
-- url     : https://prove2.me/submissions/9671ccc8-bd96-4aab-93e0-6c8b8a5bcbcc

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
theorem _root_.solution {F E ι : Type} [Field F] [Field E] [Algebra F E] {x : ι → E}
    (hx : AlgebraicIndependent F x) :
    Algebra.trdeg F (IntermediateField.adjoin F (Set.range x)) = Cardinal.mk ι := by
  rw [← hx.aevalEquivField.trdeg_eq]
  have : Algebra.IsAlgebraic (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  exact ((IsTranscendenceBasis.mvPolynomial ι F).algebraMap_comp
    (A := FractionRing (MvPolynomial ι F))).cardinalMk_eq_trdeg.symm
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
