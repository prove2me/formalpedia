-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.tL_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:27:49.285766+00:00
-- url     : https://prove2.me/submissions/b2f00baa-c2c5-448c-85ba-272efd108373

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_e2.hex_d5.Thm_Formalism_FourierDecayAlt_P_Qx6_first_basis_index_val_zero
import Theorems.hex_d5.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx6_first_basis_lt_last_basis
import Theorems.hex_b9.hex_1c.Thm_Formalism_FourierDecayAlt_P_Qx6_ne_first_basis_of_lt
import Theorems.hex_ad.hex_88.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_ybv
import Theorems.hex_71.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_yv
import Theorems.hex_c9.hex_41.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_xv
import Theorems.hex_aa.hex_ab.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_xbv
import Theorems.hex_48.hex_55.Thm_Formalism_FourierDecayAlt_P_Qx6_double_sum_delta_collapse
import Theorems.hex_bf.hex_f4.Thm_Formalism_FourierDecayAlt_P_Qx6_quadruple_sum_delta_collapse
import Theorems.hex_6c.hex_df.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_neg_one_even
import Theorems.hex_08.hex_c3.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_neg_one_two
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ)
    (l : Fin r) (Y : ℂ) (f : Mx k r → E) {c : ℂ} (hc : c ≠ 0) {g₁ : Mx k r} (hg₁ : g₁ ∈ Glev k r l.succ) :
    tL k r z z' l.castSucc Y 0 1 f (w1 k r l c * g₁) =
        -(c • qminorOp (EH k r) (posL k r l.castSucc ∘ skip1 (e0 k l)) (posL k r l.castSucc ∘ skip1 (e0 k l))
          (uC k r l.castSucc Y - 1) f (w1 k r l c * g₁)) ∧
      tL k r z z' l.castSucc Y 1 0 f (w1 k r l c * g₁) =
        -(star c • qminorOp (EH k r) (posL k r l.castSucc ∘ skip1 (es0 k l)) (posL k r l.castSucc ∘ skip1 (es0 k l))
          (uC k r l.castSucc Y) f (w1 k r l c * g₁)) ∧
      tL k r z z' l.castSucc Y 1 1 f (w1 k r l c * g₁) =
        (c * star c) • qminorOp (EH k r) (posL k r l.castSucc ∘ skip2 (e0 k l) (es0 k l))
          (posL k r l.castSucc ∘ skip2 (e0 k l) (es0 k l)) (uC k r l.castSucc Y - 1) f (w1 k r l c * g₁) := by
  refine ⟨?_, ?_, ?_⟩
  · show -(chatL (EH k r) (posL k r l.castSucc) (uC k r l.castSucc Y - 1) (fun _ => xv k r z' l.castSucc)
        (ybv k r z l.castSucc) f (w1 k r l c * g₁)) = _
    congr 1
    unfold chatL
    simp only [cell_ybv z l c hg₁, cell_xv z' l]
    rw [double_sum_delta_collapse (fun i j : Fin (mdim k r l.castSucc) => (-1 : ℂ) ^ ((i : ℕ) + (j : ℕ))) (e0 k l) (e0 k l) c 1
      (fun i j => qminorOp (EH k r) (posL k r l.castSucc ∘ skip1 i) (posL k r l.castSucc ∘ skip1 j)
        (uC k r l.castSucc Y - 1) f (w1 k r l c * g₁))]
    simp [first_basis_index_val_zero]
  · show -(chatL (EH k r) (posL k r l.castSucc) (uC k r l.castSucc Y) (yv k r z l.castSucc)
        (fun _ => xbv k r z' l.castSucc) f (w1 k r l c * g₁)) = _
    congr 1
    unfold chatL
    simp only [cell_yv z l hc hg₁, cell_xbv z' l]
    rw [double_sum_delta_collapse (fun i j : Fin (mdim k r l.castSucc) => (-1 : ℂ) ^ ((i : ℕ) + (j : ℕ))) (es0 k l) (es0 k l) 1
      (star c) (fun i j => qminorOp (EH k r) (posL k r l.castSucc ∘ skip1 i) (posL k r l.castSucc ∘ skip1 j)
        (uC k r l.castSucc Y) f (w1 k r l c * g₁))]
    rw [cell_neg_one_two]
    simp
  · show -(chat2L (EH k r) (posL k r l.castSucc) (uC k r l.castSucc Y - 1) (yv k r z l.castSucc)
        (fun _ => xv k r z' l.castSucc) (ybv k r z l.castSucc) (fun _ => xbv k r z' l.castSucc) f
        (w1 k r l c * g₁)) = _
    have hne := (first_basis_lt_last_basis (k := k) l).ne
    rw [show chat2L (EH k r) (posL k r l.castSucc) (uC k r l.castSucc Y - 1) (yv k r z l.castSucc)
        (fun _ => xv k r z' l.castSucc) (ybv k r z l.castSucc) (fun _ => xbv k r z' l.castSucc) f
        (w1 k r l c * g₁) = ∑ i, ∑ i', ∑ j, ∑ j', if i = e0 k l ∧ i' = es0 k l ∧ j = e0 k l ∧ j' = es0 k l then
          (-(c * star c)) • qminorOp (EH k r) (posL k r l.castSucc ∘ skip2 i i') (posL k r l.castSucc ∘ skip2 j j')
            (uC k r l.castSucc Y - 1) f (w1 k r l c * g₁) else 0 from ?_]
    · rw [quadruple_sum_delta_collapse (fun i i' j j' => (-(c * star c)) • qminorOp (EH k r) (posL k r l.castSucc ∘ skip2 i i')
        (posL k r l.castSucc ∘ skip2 j j') (uC k r l.castSucc Y - 1) f (w1 k r l c * g₁))]
      rw [neg_smul, neg_neg]
    · unfold chat2L
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      simp only [cell_yv z l hc hg₁, cell_ybv z l c hg₁, cell_xv z' l, cell_xbv z' l]
      by_cases h : i < i' ∧ j < j'
      · rw [if_pos h]
        have hi' : i' ≠ e0 k l := ne_first_basis_of_lt h.1
        have hj' : j' ≠ e0 k l := ne_first_basis_of_lt h.2
        by_cases hall : i = e0 k l ∧ i' = es0 k l ∧ j = e0 k l ∧ j' = es0 k l
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := hall
          simp only [and_self, ↓reduceIte, hne, hne.symm, cell_neg_one_even]
          congr 1
          ring
        · rw [if_neg hall]
          by_cases a1 : i = e0 k l <;> by_cases a2 : i' = es0 k l <;> by_cases a3 : j = e0 k l <;>
            by_cases a4 : j' = es0 k l <;>
            first
            | (simp [a1, a2, a3, a4, hi', hj', hne, hne.symm]; done)
            | exact absurd ⟨a1, a2, a3, a4⟩ hall
      · rw [if_neg h, if_neg]
        rintro ⟨rfl, rfl, rfl, rfl⟩
        exact h ⟨first_basis_lt_last_basis l, first_basis_lt_last_basis l⟩
end Formalism.FourierDecayAlt.P.Qx6
