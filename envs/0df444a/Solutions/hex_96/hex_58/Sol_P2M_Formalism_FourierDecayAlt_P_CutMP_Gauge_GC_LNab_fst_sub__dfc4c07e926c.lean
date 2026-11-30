-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_sub__dfc4c07e926c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:59:11.00629+00:00
-- url     : https://prove2.me/submissions/5697dc92-f82c-4aff-830b-a1becd026982

import Definitions.hex_2a.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XepolNatDegree
import Definitions.hex_67.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalNablaHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
theorem _root_.solution (a b : Q.Pr V) : (a - b).1 = a.1 - b.1 := rfl
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
