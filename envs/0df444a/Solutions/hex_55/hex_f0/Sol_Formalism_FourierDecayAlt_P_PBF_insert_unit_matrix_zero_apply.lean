-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.insert_unit_matrix_zero_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:39.647358+00:00
-- url     : https://prove2.me/submissions/18340582-8796-41d7-9b54-e09cf3fe3772

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_55.hex_53.Thm_Formalism_FourierDecayAlt_P_PBF_cons_ne_zero_iff
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution {B : Type} [Ring B] (i j i0 : Fin 2) (e : Ix (Fin n)) (z' : Ix (Fin (n + 1))) :
    (eU (0 : Fin (n + 1)) i j : SlopeTestRemainingChoices (Fin (n + 1)) B) (Fin.cons i0 e) z' =
      if i0 = i ∧ z' = Fin.cons j e then 1 else 0 := by
  simp only [eU, Matrix.of_apply, Fin.cons_zero]
  have : (i0 = i ∧ z' 0 = j ∧ ∀ b, b ≠ 0 → (Fin.cons i0 e : Ix (Fin (n + 1))) b = z' b) ↔
      (i0 = i ∧ z' = Fin.cons j e) := by
    rw [← Fin.cons_self_tail z', cons_ne_zero_iff, Fin.cons_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩; rw [h2, ← h3]; exact ⟨h1, rfl⟩
    · rintro ⟨h1, h2⟩
      have h2' := Fin.cons_injective2 h2
      exact ⟨h1, h2'.1, h2'.2.symm⟩
  simp only [this]
end Formalism.FourierDecayAlt.P.PBF
