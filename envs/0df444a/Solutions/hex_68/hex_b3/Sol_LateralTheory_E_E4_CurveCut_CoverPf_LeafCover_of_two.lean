-- Prove2me | solution 1 for LateralTheory.E.E4.CurveCut.CoverPf.LeafCover_of_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:07:15.677547+00:00
-- url     : https://prove2.me/submissions/4351cde1-b0d4-40da-88a7-8bcf3439d632

import Definitions.hex_06.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveCut
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNeZeroIsStandardSmoothOfRelativeDimension
import Definitions.hex_3e.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProperLineCovers_CoverPf
import Theorems.hex_9b.hex_d4.Thm_LateralTheory_E_E4_CurveCut_CoverPf_leafDim1
import Theorems.hex_33.hex_a4.Thm_LateralTheory_E_E4_CurveCut_CoverPf_LeafCover_of_three

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.CurveCut LateralTheory.E.E4.CurveCut.CoverPf
open LateralTheory.E.E4
namespace LateralTheory.E.E4.CurveCut.CoverPf
theorem _root_.solution (h2 : LeafTwoPts) (hA : LeafComplAffine) : LeafCover :=
  LeafCover_of_three h2 hA leafDim1
end LateralTheory.E.E4.CurveCut.CoverPf
