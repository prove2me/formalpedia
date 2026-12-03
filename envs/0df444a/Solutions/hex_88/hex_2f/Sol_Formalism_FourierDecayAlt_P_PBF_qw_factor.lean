-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.qw_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:51:14.653153+00:00
-- url     : https://prove2.me/submissions/cc3633c2-b0e7-4882-9238-a435eb3b349d

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution {S : Type} (q : ℂ → ℂ) (u : List (Letter ℂ S)) (y : ℝ)
    (h : ∀ l ∈ u, ∃ Y : ℝ, l.pt = Y ∧ 2 < |y - Y|) : ∃ c : ℝ, 0 < c ∧ qw q u (y : ℂ) = (c : ℂ) * q y := by
  induction u with
  | nil => exact ⟨1, one_pos, by simp [qw]⟩
  | cons l u ih =>
    obtain ⟨c, hc, hce⟩ := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    obtain ⟨Y, hY, hd⟩ := h l List.mem_cons_self
    have hne : y - Y ≠ 0 := by intro h0; rw [h0] at hd; norm_num at hd
    by_cases hp : l.plus = true
    · have hD : 0 < (y - Y + 1) / (y - Y) := by
        rcases lt_or_gt_of_ne hne with h' | h'
        · have : y - Y < -2 := by
            rcases abs_cases (y - Y) with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
          exact div_pos_of_neg_of_neg (by linarith) h'
        · have : 2 < y - Y := by
            rcases abs_cases (y - Y) with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
          exact div_pos (by linarith) h'
      refine ⟨c * ((y - Y + 1) / (y - Y)), mul_pos hc hD, ?_⟩
      simp only [qw, hp, if_true, hce, hY]
      push_cast
      ring
    · have hp' : l.plus = false := by simpa using hp
      have hD : 0 < (Y - y) / (Y - y - 1) := by
        rcases lt_or_gt_of_ne hne with h' | h'
        · have : y - Y < -2 := by
            rcases abs_cases (y - Y) with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
          exact div_pos (by linarith) (by linarith)
        · have : 2 < y - Y := by
            rcases abs_cases (y - Y) with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
          exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      refine ⟨c * ((Y - y) / (Y - y - 1)), mul_pos hc hD, ?_⟩
      simp only [qw, hp', Bool.false_eq_true, if_false, hce, hY]
      push_cast
      ring
end Formalism.FourierDecayAlt.P.PBF
