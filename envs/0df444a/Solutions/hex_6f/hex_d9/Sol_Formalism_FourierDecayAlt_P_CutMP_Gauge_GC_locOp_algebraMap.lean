-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.locOp_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:44:44.938891+00:00
-- url     : https://prove2.me/submissions/ec4d81ec-e1c3-47a7-83c8-cd4ad015758b

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
import Theorems.hex_ad.hex_6a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_smul
import Theorems.hex_a0.hex_9a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_one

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
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution (z : ℂ) : LocOpQ ((algebraMap ℂ (MA.DQ P).Pr z).1) := by
  rw [show (algebraMap ℂ (MA.DQ P).Pr z).1 = z • 1 by simp [Algebra.algebraMap_eq_smul_one]; rfl]
  exact locOp_smul z locOp_one
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
