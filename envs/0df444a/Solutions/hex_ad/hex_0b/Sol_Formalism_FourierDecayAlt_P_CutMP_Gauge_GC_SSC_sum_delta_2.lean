-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC.sum_delta
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:44:36.268463+00:00
-- url     : https://prove2.me/submissions/3eb4e8c3-1fc7-4b54-b589-7a6113b0e6d9

import Definitions.hex_94.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSTr
import Definitions.hex_a3.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGauge
import Definitions.hex_22.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferFn
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSC
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) (a : ι) (c : ℂ) :
    ∑ σ, f σ * (if σ = a then c else 0) = f a * c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
