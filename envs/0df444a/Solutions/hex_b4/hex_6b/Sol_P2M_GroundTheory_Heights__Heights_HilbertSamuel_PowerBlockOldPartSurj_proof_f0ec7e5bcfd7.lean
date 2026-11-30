-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_proof_f0ec7e5bcfd7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:41:51.931028+00:00
-- url     : https://prove2.me/submissions/b5b891d0-6576-44f4-b517-c8ec63c54615

import Mathlib
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_51.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockOldPartSurj
import Theorems.hex_af.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_exists_chart_at_9dc6b42b8605
import Theorems.hex_56.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_exists_common_forms_d365cc130c59
import Theorems.hex_fd.hex_80.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_exists_ne_zero_30221138c93b
import Theorems.hex_ae.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_vanish_new_ab0c0847d5e8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open PowerBlockOldPartSurj
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PowerBlockOldPartSurj
theorem _root_.solution : PowerBlockOldPartSurj.Statement := by
  intro K _ ι _ Ω _ y a m N v hv hgen x hx
  classical
  obtain ⟨c, hxc, hyc⟩ := exists_chart_at hx
  obtain ⟨L, E, G, hG, hE, hGy⟩ := exists_common_forms y c hyc a m N v hv
  obtain ⟨j, hj⟩ := exists_ne_zero hyc hgen hG hE hGy hx hxc
  refine ⟨addBlock x fun j => eval x (map (Int.castRingHom ℂ) (G j)), ⟨fun k => ?_, fun f hf => ?_⟩, rfl⟩
  · cases k with
    | none => exact ⟨j, hj⟩
    | some k => exact ⟨c k, hxc k⟩
  · exact vanish_new y v E _ G hG hGy hx hf
end PowerBlockOldPartSurj
end GroundTheory.Heights₂.Heights.HilbertSamuel
