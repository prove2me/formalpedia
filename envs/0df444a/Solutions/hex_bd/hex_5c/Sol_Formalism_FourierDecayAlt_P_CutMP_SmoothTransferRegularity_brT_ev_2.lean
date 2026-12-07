-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.brT_ev
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:48:01.329842+00:00
-- url     : https://prove2.me/submissions/21c7acd2-2f34-455c-9b04-199839df4f4b

import Definitions.hex_af.hex_22.Def_Formalism_UnipotentAdelicQuotients_EllReg
import Definitions.hex_ff.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSmoothOfRegularity
import Definitions.hex_bb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEllRegBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
open MeasureTheory
open scoped ContDiff
variable {d : ℕ}
theorem solution (j : Fin d) : brT d (ZetaZeros.D.EllReg.ev j) = Pi.single j 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
