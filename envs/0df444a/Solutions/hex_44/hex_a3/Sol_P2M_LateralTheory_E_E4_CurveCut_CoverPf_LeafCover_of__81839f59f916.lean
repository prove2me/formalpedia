-- Prove2me | solution 1 for P2M_LateralTheory_E_E4_CurveCut_CoverPf_LeafCover_of__81839f59f916
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:52:10.564331+00:00
-- url     : https://prove2.me/submissions/9e125a94-51e2-42d4-9a47-3043a96be192

import Definitions.hex_06.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveCut
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNeZeroIsStandardSmoothOfRelativeDimension
import Definitions.hex_3e.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProperLineCovers_CoverPf
import Theorems.hex_3d.hex_78.Thm_LateralTheory_E_E4_CurveCut_CoverPf_LeafCover_of
import Theorems.hex_b0.hex_3d.Thm_LateralTheory_E_E4_CurveCut_CoverPf_LeafDedOpen_of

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
theorem _root_.solution (hA : LeafAffCover) (hR : LeafDedRing) : LeafCover :=
  LeafCover_of hA (LeafDedOpen_of hR)
end LateralTheory.E.E4.CurveCut.CoverPf
