-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:28:37.720846+00:00
-- url     : https://prove2.me/submissions/1356d1eb-ccac-439f-9119-ee7276d86f17

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
import Theorems.hex_81.hex_38.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_locOp_zero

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
theorem _root_.solution (x : M.Ty P → (MA.DQ P).Pr) (hx : ∀ π, LocOpQ (x π).1) : EntOK P (Matrix.diagonal x) := by
  intro π π'
  by_cases h : π = π'
  · subst h
    rw [Matrix.diagonal_apply_eq]
    exact hx π
  · rw [Matrix.diagonal_apply_ne _ h]
    exact locOp_zero
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
