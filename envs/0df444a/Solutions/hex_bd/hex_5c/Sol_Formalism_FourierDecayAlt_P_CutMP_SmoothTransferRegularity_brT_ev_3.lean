-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.brT_ev
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:35:05.417497+00:00
-- url     : https://prove2.me/submissions/11102035-b744-4e40-86c7-0c2c6c4e1b3d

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold brT; try unfold ZetaZeros.D.EllReg.ev; try unfold Pi.single; first | rfl | omega | ring | norm_num | simp_all | grind)
