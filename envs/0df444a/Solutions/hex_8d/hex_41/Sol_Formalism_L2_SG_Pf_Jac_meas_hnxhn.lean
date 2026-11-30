-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Jac.meas_hnxhn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:43:33.362148+00:00
-- url     : https://prove2.me/submissions/e732093f-7d6a-428d-ad77-240424d1adc6

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
import Theorems.hex_dc.hex_1c.Thm_Formalism_L2_SG_Pf_Jac_mulMt_meas
import Theorems.hex_b5.hex_9c.Thm_Formalism_L2_SG_Pf_Jac_invMt_meas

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
theorem _root_.solution :
    Measurable fun p : ((((Mt k r × Mt k r) × Mt k r) × Mt k r) × Mt k r) =>
      (fun i j => (Matrix.of p.1.1.1.2 * Matrix.of p.1.2 * Matrix.of p.1.1.1.1 *
        (Matrix.of p.1.1.2 * Matrix.of p.2)⁻¹) i j : Mt k r) := by
  have e : (fun p : ((((Mt k r × Mt k r) × Mt k r) × Mt k r) × Mt k r) =>
      (fun i j => (Matrix.of p.1.1.1.2 * Matrix.of p.1.2 * Matrix.of p.1.1.1.1 *
        (Matrix.of p.1.1.2 * Matrix.of p.2)⁻¹) i j : Mt k r)) = fun p =>
      (fun i j => (Matrix.of (fun i j => (Matrix.of (fun i j => (Matrix.of p.1.1.1.2 * Matrix.of p.1.2) i j : Mt k r) *
        Matrix.of p.1.1.1.1) i j : Mt k r) *
        Matrix.of (fun i j => ((Matrix.of (fun i j => (Matrix.of p.1.1.2 * Matrix.of p.2) i j : Mt k r))⁻¹) i j : Mt k r))
        i j : Mt k r) := by
    funext p; rfl
  rw [e]
  refine mulMt_meas (mulMt_meas (mulMt_meas ?_ ?_) ?_) (invMt_meas (mulMt_meas ?_ ?_)) <;> fun_prop
end Formalism.L2.SG.Pf.Jac
