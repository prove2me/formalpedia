-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_proof_0bcf3a56bb78
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:53:26.020129+00:00
-- url     : https://prove2.me/submissions/e51db790-5057-410e-a34f-4cf85686e133

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Theorems.hex_ce.hex_05.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_range_eq_of_isCanonicalFrom_4d6e406fb4e2
import Theorems.hex_22.hex_55.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_exists_isCanonicalFrom_ea1c12b8e0c0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace CanonicalFiltration
theorem _root_.solution (h₁ : DegreeBoundedFinite.Statement) (h₂ : DegreeSupInf.Statement) :
    CanonicalFiltration.Statement := by
  intro K _ _ E
  obtain ⟨m, f, hf⟩ := CanonicalFiltration.exists_isCanonicalFrom E h₁ h₂ ⊥ E.saturated_bot
  refine ⟨m, f, (CanonicalFiltration.isCanonicalFrom_bot_iff E f).mp hf, fun m' g hg ↦ ?_⟩
  exact CanonicalFiltration.range_eq_of_isCanonicalFrom E h₂ ⊥
    ((CanonicalFiltration.isCanonicalFrom_bot_iff E g).mpr hg) hf
end CanonicalFiltration
end GroundTheory.Heights₂.Heights
