-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvScal.card_Icc_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:24:18.823588+00:00
-- url     : https://prove2.me/submissions/c54615e7-6b32-4c7f-94f9-d2eeb4ce50fd

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
import Definitions.hex_4e.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvScal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvScal
noncomputable section
theorem solution (n : ℕ) : (Finset.Icc 1 n).card = n := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Finset.Icc; try unfold card; first | rfl | simp_all | ring | omega | grind | aesop)
