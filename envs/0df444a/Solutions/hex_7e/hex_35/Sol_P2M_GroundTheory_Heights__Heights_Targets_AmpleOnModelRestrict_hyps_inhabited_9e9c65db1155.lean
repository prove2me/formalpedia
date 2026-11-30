-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_AmpleOnModelRestrict_hyps_inhabited_9e9c65db1155
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:47:03.42145+00:00
-- url     : https://prove2.me/submissions/aa46e160-2bb6-4280-8d20-4663773a10d4

import Mathlib
import Definitions.hex_05.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMSmallSection
import Definitions.hex_1d.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMLift
import Definitions.hex_bc.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StAmpleOnModelRestrict
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_73.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_ArithNMInhabitants
import Theorems.hex_5b.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mCoordIdeal_y_e947815fd601
import Theorems.hex_0e.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_Targets_isAmpleOnModel_projLine_78318a93881a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
namespace AmpleOnModelRestrict
theorem _root_.solution :
    Geo.mCoordIdeal (ι := ArakelovGeometry.GlobalTheory (Fin 2)) ProjLine.y ≤ Geo.mCoordIdeal (ι := ArakelovGeometry.GlobalTheory (Fin 2)) (fun _ => (1 : ℚ)) ∧
      IsAmpleOnModel (ι := ArakelovGeometry.GlobalTheory (Fin 2)) ProjLine.y ProjLine.fsLine1.a :=
  ⟨by rw [ProjLine.mCoordIdeal_y]; exact bot_le, isAmpleOnModel_projLine⟩
end AmpleOnModelRestrict
end GroundTheory.Heights₂.Heights.Targets
