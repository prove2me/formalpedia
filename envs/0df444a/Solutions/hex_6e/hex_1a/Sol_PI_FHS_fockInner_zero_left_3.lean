-- Prove2me | solution 3 for PI.FHS.fockInner_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:57:39.427696+00:00
-- url     : https://prove2.me/submissions/581b9ab0-d3b5-49e1-b410-1c4f6dcb30ca

import Definitions.hex_f4.hex_a0.Def_Formalism_PeriodIntegrals_JointBlockShapes_MinusPart
import Definitions.hex_65.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockHarmonicSplitting_FockInnerSelfReNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PI PI.FHS
variable {σ : Type*}
theorem solution (Q : MvPolynomial σ ℂ) : FockH1Action.fockInner 0 Q = 0 := by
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
  | (try unfold FockH1Action.fockInner; first | rfl | ring | abel | norm_num | simp_all | grind)
