-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Jac.const_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:39:56.22259+00:00
-- url     : https://prove2.me/submissions/13974735-ae59-4f9e-b635-386cadaa6e62

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
import Theorems.hex_82.hex_c6.Thm_Formalism_L2_SG_Pf_Jac_volU_pos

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
theorem _root_.solution {T T' a a' κ : ℝ} (hT : 0 < T) (hT' : 0 < T') (ha : 0 < a) (ha' : 0 < a') (hκ : 0 < κ) :
    2 ^ r * wbConst k T T' a a' = jacConst k r T T' a a' κ * (κ * κ) := by
  have hV := volU_pos (k - 1)
  unfold wbConst jacConst
  field_simp
  ring
end Formalism.L2.SG.Pf.Jac
