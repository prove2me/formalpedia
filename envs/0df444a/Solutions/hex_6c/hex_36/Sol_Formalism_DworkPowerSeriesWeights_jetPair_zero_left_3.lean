-- Prove2me | solution 3 for Formalism.DworkPowerSeriesWeights.jetPair_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:05:27.580145+00:00
-- url     : https://prove2.me/submissions/69e79597-f069-44cc-8c81-a212e76a8d21

import Definitions.hex_67.hex_f2.Def_Formalism_GaussJetBounds_StatementJ
import Definitions.hex_34.hex_ae.Def_Formalism_GaussJetBounds_GaussJetProofs_ThmAOp
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds
variable {K : Type u} [Field K] {ι : Type}
theorem solution (F : MvPowerSeries ι K) : jetPair (0 : MvPolynomial ι K) F = 0 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold MvPolynomial; first | rfl | ring | abel | norm_num | simp_all | grind)
