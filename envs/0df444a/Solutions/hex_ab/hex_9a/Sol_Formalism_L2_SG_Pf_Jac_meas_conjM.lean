-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Jac.meas_conjM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:48:42.601163+00:00
-- url     : https://prove2.me/submissions/037b1cbf-f87c-4426-a81e-30213c88f976

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
import Theorems.hex_dc.hex_1c.Thm_Formalism_L2_SG_Pf_Jac_mulMt_meas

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Jac
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.Jac
theorem _root_.solution (h : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : Measurable (conjM (k := k) (r := r) h) := by
  have e : conjM (k := k) (r := r) h = fun x =>
      (fun i j => (Matrix.of (fun i j => (Matrix.of (h : Mt k r) * Matrix.of x) i j : Mt k r) *
        Matrix.of ((h⁻¹ : Matrix _ _ ℂ) : Mt k r)) i j : Mt k r) := by
    funext x; rfl
  rw [e]
  exact mulMt_meas (mulMt_meas measurable_const measurable_id) measurable_const
end Formalism.L2.SG.Pf.Jac
