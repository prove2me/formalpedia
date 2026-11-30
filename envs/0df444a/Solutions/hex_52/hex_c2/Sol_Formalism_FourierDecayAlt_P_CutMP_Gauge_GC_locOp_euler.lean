-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.locOp_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:55:23.390415+00:00
-- url     : https://prove2.me/submissions/770f5784-6180-427d-b218-be3ca43bbb31

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
import Theorems.hex_ed.hex_86.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_dirE_zeta
import Theorems.hex_c0.hex_42.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_fderiv_zeta_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution (v : M.Var r) (hv : ((ofLex v).1 : ℕ) = r) : LocOpQ (MA.eulerQ (TT := TT) v) := by
  intro h₁ h₂ c V hV hag q hq hqV
  show MA.coordE v q.1 * MA.wirt v (MA.ext h₁.1) q.1 = MA.coordE v q.1 * MA.wirt v (MA.ext h₂.1) q.1
  unfold MA.wirt
  rw [dirE_zeta v hv]
  have hI : Complex.I • ((0 : Fin r → ℂ), (1 : ℂ)) = ((0 : Fin r → ℂ), Complex.I) := by
    ext <;> simp
  rw [hI, fderiv_zeta_local h₁.2 h₂.2 c V hV hag q hq hqV 1, fderiv_zeta_local h₁.2 h₂.2 c V hV hag q hq hqV Complex.I]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
