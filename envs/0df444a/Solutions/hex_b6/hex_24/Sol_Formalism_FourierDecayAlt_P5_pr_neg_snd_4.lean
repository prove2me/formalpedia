-- Prove2me | solution 4 for Formalism.FourierDecayAlt.P5.pr_neg_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:20:21.655089+00:00
-- url     : https://prove2.me/submissions/966e2694-d64e-4791-a751-c89cb7530174

import Definitions.hex_5b.hex_e8.Def_Formalism_HermitianCurvature_TopEntryWaveEquation
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_84.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
theorem solution (a : Pr V) : (-a).2.unop = -a.2.unop := by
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
  | (try unfold unop; first | rfl | simp_all | ring | omega | grind | aesop)
