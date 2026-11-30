-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_isPsh_max_1dbc6c342ed6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:50:43.31282+00:00
-- url     : https://prove2.me/submissions/2099aa69-6f0f-4011-bdf0-fdf0e4fb3056

import Mathlib
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_ca.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StPshLocal
import Definitions.hex_f8.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PPshLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open ReciprocityTheory.AnForm.A
open MeasureTheory Metric Filter Topology Set Real
noncomputable section
variable {D : ℕ} {U : Set (Fin D → ℂ)} {φ : (Fin D → ℂ) → ℝ}
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace PshLocal
theorem _root_.solution {W : Set (Fin D → ℂ)} (h : IsPsh W φ) (a : ℝ) :
    IsPsh W (fun x => max (φ x) a) := by
  refine ⟨h.1.sup upperSemicontinuousOn_const, fun z w hd => ?_⟩
  obtain ⟨hi, hm⟩ := h.2 z w hd
  have hca : CircleIntegrable (fun _ : ℂ => a) 0 1 := intervalIntegrable_const
  have hi' : CircleIntegrable (fun ζ : ℂ => max (φ (z + ζ • w)) a) 0 1 :=
    ⟨hi.1.sup hca.1, hi.2.sup hca.2⟩
  refine ⟨hi', max_le ?_ ?_⟩
  · exact hm.trans (circleAverage_mono hi hi' fun x _ => le_max_left _ _)
  · calc a = circleAverage (fun _ : ℂ => a) 0 1 := (circleAverage_const a 0 1).symm
      _ ≤ _ := circleAverage_mono hca hi' fun x _ => le_max_right _ _
end PshLocal
end GroundTheory.Heights₂.Heights.NineStatements
