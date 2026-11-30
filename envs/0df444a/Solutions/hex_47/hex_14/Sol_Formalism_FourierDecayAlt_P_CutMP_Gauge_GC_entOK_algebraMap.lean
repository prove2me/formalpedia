-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:03:26.85462+00:00
-- url     : https://prove2.me/submissions/aa828bd5-af56-40fc-b750-90f83850ae0e

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
import Theorems.hex_81.hex_38.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_zero
import Theorems.hex_6f.hex_d9.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_algebraMap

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
theorem _root_.solution (z : ℂ) : EntOK P (algebraMap ℂ (MA.A P (MA.DQ P)) z) := by
  rw [Matrix.algebraMap_eq_diagonal]
  intro π π'
  by_cases h : π = π'
  · subst h
    rw [Matrix.diagonal_apply_eq]
    exact locOp_algebraMap P z
  · rw [Matrix.diagonal_apply_ne _ h]
    exact locOp_zero
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
