-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.locOp_dzb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:11:42.239839+00:00
-- url     : https://prove2.me/submissions/8dd64a21-b5ac-4dc2-a7d1-3e0c8f6097a9

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
import Theorems.hex_7f.hex_da.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_mul
import Theorems.hex_6b.hex_98.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_mulOp
import Theorems.hex_52.hex_c2.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_euler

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
theorem _root_.solution : LocOpQ (MA.DQ P).dzbP.1 := by
  show LocOpQ ((MA.DQ P).mulOp ((MA.DQ P).inv ((MA.DQ P).x M.vzb)) * (MA.DQ P).ev M.vzb)
  exact locOp_mul (locOp_mulOp _) (locOp_euler M.vzb (by simp [M.vzb]))
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
