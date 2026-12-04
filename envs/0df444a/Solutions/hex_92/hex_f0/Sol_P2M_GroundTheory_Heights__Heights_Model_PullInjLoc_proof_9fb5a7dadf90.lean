-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_PullInjLoc_proof_9fb5a7dadf90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:16:06.387448+00:00
-- url     : https://prove2.me/submissions/7b514ae3-9dc1-4bd2-887a-eb72266d32ed

import Mathlib
import Definitions.hex_f6.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsPullInjLoc
import Definitions.hex_29.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsLocSectionsInj
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Definitions.hex_cb.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PGenericPullInj
import Definitions.hex_3c.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullInjLoc
import Theorems.hex_96.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Model_ClearDenominators_proof_2cf1ed1069ad
import Theorems.hex_d4.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Model_GenericPullInj_proof_3c28fd6ff7dc
import Theorems.hex_e5.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_proof_5013a92d79b5
import Theorems.hex_0a.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Model_VectorBundleRestrict_proof_7423c8d31f2c
import Theorems.hex_18.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Model_pullSectionOn_injective_of_app_69a59355bfc7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.Model
namespace PullInjLoc
theorem _root_.solution (h₁ : LocSectionsInj.Statement) : PullInjLoc.Statement := by
  intro X f _ _ p U G hG
  obtain ⟨m, hm, hpm, H⟩ := h₁ X f p
  refine ⟨m, hm, hpm, fun n hn hmn hpn V hV => ?_⟩
  apply pullSectionOn_injective_of_app PullbackBasis.proof.{0} _ G hG V
  intro W hW
  rw [morphismRestrict_app]
  refine (ConcreteCategory.bijective_of_isIso
    ((baseChange f (ZLoc p)).presheaf.map
      (eqToHom (image_morphismRestrict_preimage (baseChangeMap f (ZLoc p)) U W)).op)).1.comp
    (H n (fun h => hpn (Int.natCast_dvd_natCast.mp h)) (Int.natCast_dvd_natCast.mpr hmn) _ ?_)
  rintro _ ⟨x, hxW, rfl⟩
  exact hV (hW hxW)
end PullInjLoc
end GroundTheory.Heights₂.Heights.Model
