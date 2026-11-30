-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_BH_VL_measurableSet_expBall__a932ff632d0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:34.812492+00:00
-- url     : https://prove2.me/submissions/f6e72d30-0b9b-452a-8397-4d710a6bdfed

import Mathlib
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_17.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolLim
import Theorems.hex_ee.hex_8c.Thm_Formalism_L2_SG_Pf_BH_measurableSet_expBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.VL
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.BH.VL
theorem _root_.solution (S : Set (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)) (t : ℝ) :
    MeasurableSet (expBall (k := k) (r := r) S t) := by
  rcases lt_or_ge 0 t with ht | ht
  · exact measurableSet_expBall S t ht
  · have : Metric.ball (0 : Formalism.MainNotions.S.lieE S) t = ∅ := Metric.ball_eq_empty.2 ht
    unfold expBall; rw [this, Set.image_empty]; exact MeasurableSet.empty
end Formalism.L2.SG.Pf.BH.VL
