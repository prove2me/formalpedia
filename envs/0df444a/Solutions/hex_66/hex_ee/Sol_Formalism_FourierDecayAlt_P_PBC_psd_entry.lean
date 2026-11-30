-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.psd_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:23:55.577021+00:00
-- url     : https://prove2.me/submissions/3865e30f-52b7-41ca-b68b-082e2ab8b2ef

import Definitions.hex_af.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_3c.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCKer
import Theorems.hex_18.hex_37.Thm_Formalism_FourierDecayAlt_P_PBC_psd_herm
import Theorems.hex_42.hex_35.Thm_Formalism_FourierDecayAlt_P_PBC_psd_diag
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution {Z : Type} (P : Finset Z) (K : Z → Z → ℂ) (hK : TB.PSDOn P K) {p q : Z} (hp : p ∈ P)
    (hq : q ∈ P) : ‖K p q‖ ^ 2 ≤ (K p p).re * (K q q).re := by
  let f : Fin 2 → P := ![⟨p, hp⟩, ⟨q, hq⟩]
  have h := (hK.submatrix f).det_nonneg
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.submatrix_apply, Matrix.of_apply, f, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h
  have hqp := psd_herm P K hK hp hq
  rw [hqp, Complex.mul_conj] at h
  have hpd := psd_diag P K hK hp
  have hqd := psd_diag P K hK hq
  have e1 : (K p p) = ((K p p).re : ℂ) := by
    apply Complex.ext <;> simp [(Complex.nonneg_iff.mp hpd).2.symm]
  have e2 : (K q q) = ((K q q).re : ℂ) := by
    apply Complex.ext <;> simp [(Complex.nonneg_iff.mp hqd).2.symm]
  rw [e1, e2, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.zero_le_real] at h
  linarith
end Formalism.FourierDecayAlt.P.PBC
