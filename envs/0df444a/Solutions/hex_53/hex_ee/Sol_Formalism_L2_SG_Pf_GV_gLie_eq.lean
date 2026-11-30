-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GV.gLie_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:30:39.53741+00:00
-- url     : https://prove2.me/submissions/1f51f70c-bf07-4ed9-8e47-e4afc5be136e

import Mathlib
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_9e.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolP
import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_8a.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_UnGrpHaarProbExists
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
import Theorems.hex_9d.hex_cf.Thm_Formalism_L2_SG_Pf_GV_lieOf_U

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
open Formalism.MainNotions.S
variable {k : ℕ}
namespace Formalism.L2.SG.Pf.GV
theorem _root_.solution : Gauge.gLie (εT k) = (skewH k).map RLk := by
  unfold Gauge.gLie lieE
  rw [lieOf_U]
  have : (fun X => (WithLp.equiv 2 _).symm (realifyFun X)) '' (skewH k : Set (Matrix (Fin k) (Fin k) ℂ)) =
      (RLk : Matrix (Fin k) (Fin k) ℂ → _) '' (skewH k : Set (Matrix (Fin k) (Fin k) ℂ)) := rfl
  rw [this, Submodule.span_image, Submodule.span_eq]
end Formalism.L2.SG.Pf.GV
