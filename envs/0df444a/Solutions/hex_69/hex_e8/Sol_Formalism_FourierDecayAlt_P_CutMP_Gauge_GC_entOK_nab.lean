-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_nab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:42:17.220382+00:00
-- url     : https://prove2.me/submissions/711ff253-f43c-494f-b35e-5ea07b146180

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
import Theorems.hex_e1.hex_29.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_add
import Theorems.hex_7f.hex_da.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_mul
import Theorems.hex_ad.hex_6a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_smul
import Theorems.hex_6b.hex_98.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_mulOp
import Theorems.hex_7d.hex_3d.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_diag
import Theorems.hex_e2.hex_64.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_dz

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
theorem _root_.solution : EntOK P (MA.nabA P (MA.DQ P)) := by
  refine entOK_diag P _ fun π => ?_
  show LocOpQ ((MA.DQ P).dzP.1 + (M.aC P π : ℂ) • ((MA.DQ P).mulOp ((MA.DQ P).x M.vzb) *
    (MA.DQ P).mulOp ((MA.DQ P).inv ((MA.DQ P).gg P.TT))))
  exact locOp_add (locOp_dz P) (locOp_smul _ (locOp_mul (locOp_mulOp _) (locOp_mulOp _)))
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
