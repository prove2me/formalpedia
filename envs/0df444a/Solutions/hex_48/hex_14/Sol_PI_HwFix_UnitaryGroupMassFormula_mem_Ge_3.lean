-- Prove2me | solution 3 for PI.HwFix.UnitaryGroupMassFormula.mem_Ge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:30:55.242247+00:00
-- url     : https://prove2.me/submissions/eb726bfd-5fb6-4064-820d-2c0d85752740

import Mathlib
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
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
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
variable {σ : Type*} {K : Type*} [Field K]
theorem solution {w : σ → ℕ} {d : ℕ} {F : MvPolynomial σ K} :
    F ∈ Ge w d ↔ ∀ m, Finsupp.weight w m < d → coeff m F = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Finsupp.weight; try unfold coeff; first | tauto | simp_all | grind | aesop)
