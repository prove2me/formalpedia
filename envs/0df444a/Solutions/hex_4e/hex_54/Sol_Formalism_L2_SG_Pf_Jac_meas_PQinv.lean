-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Jac.meas_PQinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:44:37.460227+00:00
-- url     : https://prove2.me/submissions/58957422-8a4f-4ec6-b172-4a792f4bec5d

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
theorem _root_.solution {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (P Q : α → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hP : Continuous P) (hQ : Continuous Q) :
    Measurable fun a => (fun i j => (P a * (Q a)⁻¹) i j : Mt k r) := by
  let P' : α → Mt k r := fun a => P a
  let Q' : α → Mt k r := fun a => Q a
  have hP' : Continuous P' := hP
  have hQ' : Continuous Q' := hQ
  exact mulMt_meas hP'.measurable (invMt_meas hQ'.measurable)
end Formalism.L2.SG.Pf.Jac
