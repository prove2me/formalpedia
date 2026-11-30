-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_InvEig_conclusion__927515c4ebd0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:38:05.632947+00:00
-- url     : https://prove2.me/submissions/6c75f6b9-632a-4687-b8b4-a5db074634da

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
import Theorems.hex_a4.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_core_row
import Theorems.hex_90.hex_0f.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_smono_succAbove
import Theorems.hex_90.hex_2f.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_rowsR_eq
import Theorems.hex_14.hex_eb.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_sum_emb
import Theorems.hex_1d.hex_62.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_index_embedding_injective
import Theorems.hex_c4.hex_60.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_comp_inj
import Theorems.hex_35.hex_a7.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_zeta_zero
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_4e.hex_1e.Thm_PI_UnitaryCorollaryDerivatives_DjC_sum_emb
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.InvEig
theorem _root_.solution {z' : Fin (2 * r + k + 1) → ℂ} (hz' : inWb k r z') (P : B.Mat k r)
    (hPV0 : ∀ i j : Fin (2 * r + k + 1), r + k < i.val → j.val ≤ r + k → P i j = 0)
    (hdet : P.det = (P.submatrix (e0 k r) (e0 k r)).det)
    (hζ : (fun p => herm (Hpk k r) (bvec (e0 k r p)) z') ᵥ* (P.submatrix (e0 k r) (e0 k r)) =
      (fun p => herm (Hpk k r) (bvec (e0 k r p)) z'))
    (c : Fin (r + k) → Fin (2 * r + k + 1)) (hc : StrictMono c) :
    ∑ i, alP k r z' i * (P.submatrix c (rowsR k r i)).det =
      P.det * ∑ i, alP k r z' i * (if c = rowsR k r i then 1 else 0) := by
  classical
  have hR : ∀ (i : Fin (k + 1)) (l : Fin (r + k)), (rowsR k r i l).val ≤ r + k := fun i l => by
    simp only [rowsR]; split_ifs <;> omega
  by_cases hX : ∃ l, r + k < (c l).val
  · obtain ⟨l, hl⟩ := hX
    have h0 : ∀ i, (P.submatrix c (rowsR k r i)).det = 0 := fun i =>
      Matrix.det_eq_zero_of_row_eq_zero l (fun j => by
        simp only [Matrix.submatrix_apply]
        exact hPV0 _ _ hl (hR i j))
    have h1 : ∀ i, c ≠ rowsR k r i := fun i h => by
      have := congrFun h l
      rw [this] at hl
      have := hR i l
      omega
    simp [h0, h1]
  · push Not at hX
    set c' : Fin (r + k) → Fin (r + k + 1) := fun l => ⟨(c l).val, by have := hX l; omega⟩ with hc'def
    have hc' : StrictMono c' := fun a b hab => by
      have := hc hab
      simp only [c', Fin.lt_def] at *
      omega
    obtain ⟨j, hj⟩ := smono_succAbove c' hc'
    have hcj : c = e0 k r ∘ j.succAbove := by
      funext l
      apply Fin.ext
      have h1 := congrFun hj l
      simp only [c', Fin.ext_iff] at h1
      simp only [e0, Function.comp_apply]
      omega
    set T := P.submatrix (e0 k r) (e0 k r) with hTdef
    set ζ : Fin (r + k + 1) → ℂ := fun p => herm (Hpk k r) (bvec (e0 k r p)) z' with hζdef
    have hζ0 : ∀ p : Fin (r + k + 1), p.val < r → ζ p = 0 := fun p hp => zeta_zero hz' _ (by simp [e0]; omega)
    have hwI : ∀ i : Fin (k + 1), wI k r i = e0 k r ⟨r + i.val, by have := i.isLt; omega⟩ := fun i => Fin.ext rfl
    have emb_inj : Function.Injective
        (fun i : Fin (k + 1) => (⟨r + i.val, by have := i.isLt; omega⟩ : Fin (r + k + 1))) :=
      fun a b h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
    have notin : ∀ q : Fin (r + k + 1),
        (∀ i : Fin (k + 1), (⟨r + i.val, by have := i.isLt; omega⟩ : Fin (r + k + 1)) ≠ q) → q.val < r :=
      fun q hq => by
        by_contra hc
        exact hq ⟨q.val - r, by have := q.isLt; omega⟩ (Fin.ext (by simp only; omega))
    have hs : ∀ i : ℕ, (-1 : ℂ) ^ i = (-1 : ℂ) ^ r * (-1 : ℂ) ^ (r + i) := fun i => by
      rw [pow_add, ← mul_assoc, ← mul_pow]; simp
    have lhs : ∑ i, alP k r z' i * (P.submatrix c (rowsR k r i)).det =
        (-1 : ℂ) ^ r * ∑ p, ζ p * ((-1 : ℂ) ^ (p : ℕ) * (T.submatrix j.succAbove p.succAbove).det) := by
      rw [Finset.mul_sum, ← sum_emb _ emb_inj
        (fun p => (-1 : ℂ) ^ r * (ζ p * ((-1 : ℂ) ^ (p : ℕ) * (T.submatrix j.succAbove p.succAbove).det)))
        (fun q hq => by rw [hζ0 q (notin q hq)]; ring)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [rowsR_eq, hcj, alP, hwI, hs (i : ℕ)]
      simp only [hTdef, Matrix.submatrix_submatrix, hζdef]
      ring
    have rhs : ∑ i, alP k r z' i * (if c = rowsR k r i then 1 else 0) =
        (-1 : ℂ) ^ r * ((-1 : ℂ) ^ (j : ℕ) * ζ j) := by
      have e1 : ∀ i : Fin (k + 1), alP k r z' i * (if c = rowsR k r i then 1 else 0) =
          (fun p : Fin (r + k + 1) => if j = p then (-1 : ℂ) ^ r * ((-1 : ℂ) ^ (p : ℕ) * ζ p) else 0)
            ⟨r + i.val, by have := i.isLt; omega⟩ := by
        intro i
        dsimp only
        have iff : c = rowsR k r i ↔ j = ⟨r + i.val, by have := i.isLt; omega⟩ := by
          rw [rowsR_eq, hcj]
          constructor
          · intro h; exact Fin.succAbove_left_injective (comp_inj index_embedding_injective h)
          · intro h; rw [h]
        by_cases h : j = ⟨r + i.val, by have := i.isLt; omega⟩
        · rw [if_pos (iff.2 h), if_pos h, alP, hwI, hs (i : ℕ)]
          simp only [hζdef]
          ring
        · rw [if_neg (fun h' => h (iff.1 h')), if_neg h, mul_zero]
      simp only [e1]
      rw [sum_emb _ emb_inj (fun p : Fin (r + k + 1) => if j = p then (-1 : ℂ) ^ r * ((-1 : ℂ) ^ (p : ℕ) * ζ p) else 0)
        (fun q hq => by split_ifs <;> simp [hζ0 q (notin q hq)])]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
    rw [lhs, core_row T ζ hζ j, rhs, hdet]
    ring
end Formalism.FourierDecayAlt.P.CutMP.InvEig
