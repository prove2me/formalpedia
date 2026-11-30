-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.InvEig.betaM_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:49:23.124348+00:00
-- url     : https://prove2.me/submissions/f06ec400-ede0-49f0-9228-ed960385d058

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
import Theorems.hex_73.hex_9a.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_core_col
import Theorems.hex_90.hex_0f.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_smono_succAbove
import Theorems.hex_85.hex_37.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_colsV_eq
import Theorems.hex_d7.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_mw_X
import Theorems.hex_14.hex_eb.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_sum_emb
import Theorems.hex_a3.hex_6a.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_eV_inj
import Theorems.hex_c4.hex_60.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_comp_inj
import Theorems.hex_76.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_TV_fix
import Theorems.hex_67.hex_8f.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_det_mw_V
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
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
theorem _root_.solution {z' : Fin (2 * r + k + 1) → ℂ} {w m : B.Mat k r} (hz' : inWb k r z') (hw : w ∈ UWset k r z')
    (hm : m ∈ Nset k r) (d : Fin (r + k) → Fin (2 * r + k + 1)) (hd : StrictMono d) :
    ∑ t, beM k r z' t * ((m * w).submatrix (colsV k r t) d).det =
      (m * w).det * ∑ t, beM k r z' t * (if d = colsV k r t then 1 else 0) := by
  classical
  by_cases hX : ∃ l, (d l).val < r
  · obtain ⟨l, hl⟩ := hX
    have h0 : ∀ t, ((m * w).submatrix (colsV k r t) d).det = 0 := fun t =>
      Matrix.det_eq_zero_of_column_eq_zero l (fun i => by
        simp only [Matrix.submatrix_apply]
        exact mw_X hw hm _ _ (by simp only [colsV]; split_ifs <;> omega) hl)
    have h1 : ∀ t, d ≠ colsV k r t := fun t h => by
      have := congrFun h l
      rw [this] at hl
      simp only [colsV] at hl
      split_ifs at hl <;> omega
    simp [h0, h1]
  · push Not at hX
    set d' : Fin (r + k) → Fin (r + k + 1) := fun l => ⟨(d l).val - r, by have := (d l).isLt; omega⟩ with hd'def
    have hd' : StrictMono d' := fun a b hab => by
      have := hd hab
      have := hX a
      have := hX b
      simp only [d', Fin.lt_def] at *
      omega
    obtain ⟨j, hj⟩ := smono_succAbove d' hd'
    have hdj : d = eV k r ∘ j.succAbove := by
      funext l
      apply Fin.ext
      have h1 := congrFun hj l
      have h2 := hX l
      simp only [d', Fin.ext_iff] at h1
      simp only [eV, Function.comp_apply]
      omega
    set T := TV k r (m * w) with hTdef
    set η : Fin (r + k + 1) → ℂ := fun p => z' (eV k r p) with hηdef
    have hT : T *ᵥ η = η := TV_fix hz' hw hm
    have hη : ∀ p : Fin (r + k + 1), k < p.val → η p = 0 := fun p hp =>
      hz' _ (Or.inr (by simp [eV]; omega))
    have hwI : ∀ t : Fin (k + 1), wI k r t = eV k r ⟨t.val, by have := t.isLt; omega⟩ := fun t => Fin.ext rfl
    have emb_inj : Function.Injective (fun t : Fin (k + 1) => (⟨t.val, by have := t.isLt; omega⟩ : Fin (r + k + 1))) :=
      fun a b h => Fin.ext (by simpa using h)
    have notin : ∀ q : Fin (r + k + 1), (∀ t : Fin (k + 1), (⟨t.val, by have := t.isLt; omega⟩ : Fin (r + k + 1)) ≠ q) →
        k < q.val := fun q hq => by
      by_contra hc
      exact hq ⟨q.val, by omega⟩ (Fin.ext rfl)
    have lhs : ∑ t, beM k r z' t * ((m * w).submatrix (colsV k r t) d).det =
        ∑ p, η p * ((-1 : ℂ) ^ (p : ℕ) * (T.submatrix p.succAbove j.succAbove).det) := by
      rw [← sum_emb _ emb_inj (fun p => η p * ((-1 : ℂ) ^ (p : ℕ) * (T.submatrix p.succAbove j.succAbove).det))
        (fun q hq => by rw [hη q (notin q hq), zero_mul])]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [colsV_eq, hdj, beM, hwI]
      simp only [hTdef, TV, Matrix.submatrix_submatrix, hηdef]
      ring
    have rhs : ∑ t, beM k r z' t * (if d = colsV k r t then 1 else 0) = (-1 : ℂ) ^ (j : ℕ) * η j := by
      have e1 : ∀ t : Fin (k + 1), beM k r z' t * (if d = colsV k r t then 1 else 0) =
          (fun p : Fin (r + k + 1) => if j = p then η p * (-1 : ℂ) ^ (p : ℕ) else 0)
            ⟨t.val, by have := t.isLt; omega⟩ := by
        intro t
        dsimp only
        have iff : d = colsV k r t ↔ j = ⟨t.val, by have := t.isLt; omega⟩ := by
          rw [colsV_eq, hdj]
          constructor
          · intro h; exact Fin.succAbove_left_injective (comp_inj eV_inj h)
          · intro h; rw [h]
        by_cases h : j = ⟨t.val, by have := t.isLt; omega⟩
        · rw [if_pos (iff.2 h), if_pos h, beM, hwI]
          simp only [hηdef]
          ring
        · rw [if_neg (fun h' => h (iff.1 h')), if_neg h, mul_zero]
      simp only [e1]
      rw [sum_emb _ emb_inj (fun p : Fin (r + k + 1) => if j = p then η p * (-1 : ℂ) ^ (p : ℕ) else 0)
        (fun q hq => by split_ifs <;> simp [hη q (notin q hq)])]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      ring
    rw [lhs, core_col T η hT j, rhs, det_mw_V hw hm]
    ring
end Formalism.FourierDecayAlt.P.CutMP.InvEig
