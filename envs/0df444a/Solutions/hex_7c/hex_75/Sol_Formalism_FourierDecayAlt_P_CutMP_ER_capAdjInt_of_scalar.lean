-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ER.capAdjInt_of_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:42:13.777055+00:00
-- url     : https://prove2.me/submissions/802d6698-f030-46e2-8c3e-8a3890d0acc3

import Definitions.hex_0d.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjSCut
import Definitions.hex_1f.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjFrom
import Definitions.hex_1f.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjAsm
import Theorems.hex_21.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_capacity_adjoint_integral_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.ER
theorem _root_.solution (hS : CapAdjScalar) : CapAdjInt := capacity_adjoint_integral_scalar hS
end Formalism.FourierDecayAlt.P.CutMP.ER
