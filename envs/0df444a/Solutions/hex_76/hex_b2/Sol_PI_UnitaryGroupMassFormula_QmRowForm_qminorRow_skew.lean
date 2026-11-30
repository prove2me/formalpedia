-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.QmRowForm.qminorRow_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:08:59.426185+00:00
-- url     : https://prove2.me/submissions/08a11600-250f-4470-8408-359f3a6040e0

import Definitions.hex_7e.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowFormPermutationSplit_Development
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_6f.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowFormPermutationSplit_DoubleRowIncreasing
import Theorems.hex_ef.hex_22.Thm_PI_UnitaryGroupMassFormula_QmRowForm_glRel_opE
import Theorems.hex_b0.hex_b1.Thm_PI_UnitaryGroupMassFormula_QmRowForm_sign_revConj
import Theorems.hex_f6.hex_e3.Thm_PI_UnitaryGroupMassFormula_QmRowForm_qminorRow_eq_unop
import Theorems.hex_6c.hex_f0.Thm_Formalism_REAL_quantumMinorColSkew_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmRowForm
namespace PI.UnitaryGroupMassFormula.QmRowForm
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] {n t : ℕ} (E : Fin n → Fin n → A) (hE : GlRel E)
    (a b : Fin t → Fin n) (τ : Equiv.Perm (Fin t)) (u : ℂ) :
    PI.qminorRow E (a ∘ τ) b u = ((Equiv.Perm.sign τ : ℤ) : A) * PI.qminorRow E a b u := by
  have ha : a ∘ τ ∘ Fin.rev = (a ∘ Fin.rev) ∘ (revConj t τ) := by
    funext k; simp [revConj]
  rw [qminorRow_eq_unop, qminorRow_eq_unop, Function.comp_assoc, ha,
    quantumMinorColSkew_holds Aᵐᵒᵖ n t (opE E) (glRel_opE E hE), MulOpposite.unop_mul, MulOpposite.unop_intCast,
    sign_revConj, ((Int.cast_commute _ _).eq)]
end PI.UnitaryGroupMassFormula.QmRowForm
