-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GV.vol_gLie_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:33:49.945075+00:00
-- url     : https://prove2.me/submissions/2bfea94b-b71c-4cff-bd4b-1fa2a6fa9d00

import Mathlib
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_9e.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolP
import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_8a.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_UnGrpHaarProbExists
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
import Theorems.hex_ca.hex_be.Thm_Formalism_L2_SG_Pf_GV_finrank_gLie
import Theorems.hex_c8.hex_aa.Thm_P2M_Formalism_L2_SG_Pf_GV_ball_cast__8a673fcfeb02
import Theorems.hex_33.hex_80.Thm_Formalism_L2_SG_Pf_BH_ballDim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GV
open Formalism.MainNotions.S ReciprocityTheory.ChartRestriction.DS Formalism.L2.SG.Pf.BH.Model
variable {k : ℕ}
namespace Formalism.L2.SG.Pf.GV
theorem _root_.solution (ρ : ℝ) : volume (Metric.ball (0 : ↥(Gauge.gLie (εT k))) ρ) =
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card (Low k) + k))) ρ) := by
  rw [Formalism.L2.SG.Pf.BH.ballDim]
  exact ball_cast' _ _ (by have h := finrank_gLie (k := k); change _ = k + 2 * Fintype.card (Low k) at h; omega) ρ
end Formalism.L2.SG.Pf.GV
