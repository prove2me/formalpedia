-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Jac.conj_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:42:39.136402+00:00
-- url     : https://prove2.me/submissions/2be5f81f-41d3-40c1-a055-9b4b72874451

import Mathlib
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_b9.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstPf
import Theorems.hex_76.hex_55.Thm_Formalism_L2_SG_Pf_Jac_nilradical_measure_conj_invariant
import Theorems.hex_ab.hex_9a.Thm_Formalism_L2_SG_Pf_Jac_meas_conjM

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
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z)
    {H : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hH : H ∈ UWset k r z) {G : Mt k r → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ n, G n ∂(N1 k r) = ∫⁻ n, G (conjM H n) ∂(N1 k r) := by
  conv_lhs => rw [← nilradical_measure_conj_invariant hz hT hH]
  rw [lintegral_map hG (meas_conjM H)]
end Formalism.L2.SG.Pf.Jac
