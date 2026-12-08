-- Prove2me | solution 3 for PI.UnitaryGroupMassFormula.UnimodLocStd.rep_omega2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:56:58.782044+00:00
-- url     : https://prove2.me/submissions/2ea234d7-da49-428e-8992-d6ce6e50f14f

import Definitions.hex_5e.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepBasic
import Definitions.hex_fc.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnimodLocStd
open PI.ULS
variable (a : ℕ) (b c : ℤ) (d : ℕ) (ha : 0 < a) (hd : 0 < d) (lam : ℂ) (hlam : lam ≠ 0)
theorem solution : (cmL a b d ha hd lam hlam).ω₂ = lam * cmTheta b d := by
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
  | (try unfold cmL; try unfold lam; try unfold cmTheta; first | rfl | ring | abel | norm_num | simp_all | grind)
