-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.wPt_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:16:42.501516+00:00
-- url     : https://prove2.me/submissions/c4f3d63e-7603-4915-8d9d-59482b6bd506

import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_35.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadCorrespondenceOfParts
import Theorems.hex_65.hex_a4.Thm_Formalism_FourierDecayAlt_P_PBI_det_ptMatN_ne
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
import Theorems.hex_76.hex_62.Thm_Formalism_FourierDecayAlt_P_PBD_ptEntry_app_last
import Theorems.hex_6e.hex_50.Thm_Formalism_FourierDecayAlt_P_PBD_ptEntry_app_lt
import Theorems.hex_89.hex_a0.Thm_Formalism_FourierDecayAlt_P_PBD_ptEntry_app_row
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] PI.QnWCellW.cN_val


section
namespace Formalism.FourierDecayAlt.P.PBI
open Finset MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
private theorem det_ptMatN_append_eq_mul (h : C.LPt) (ζ : ℂ) :
    (D.ptMatN (h ++ [(1, ζ)]) (D.ptSize h + 1)).det = ζ * (D.ptMatN h (D.ptSize h)).det := by
  rw [Matrix.det_succ_row _ (Fin.last _), Finset.sum_eq_single (Fin.last _)]
  · have e1 : (D.ptMatN (h ++ [(1, ζ)]) (D.ptSize h + 1)) (Fin.last _) (Fin.last _) = ζ := by
      simp only [D.ptMatN, Fin.val_last]
      exact PBD.ptEntry_app_last ζ h
    have e2 : (D.ptMatN (h ++ [(1, ζ)]) (D.ptSize h + 1)).submatrix (Fin.last _).succAbove
        (Fin.last _).succAbove = D.ptMatN h (D.ptSize h) := by
      ext a b
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, D.ptMatN, Fin.coe_castSucc]
      exact PBD.ptEntry_app_lt ζ h a b a.2 b.2
    have e4 : ((-1 : ℂ)) ^ ((Fin.last (D.ptSize h) : ℕ) + (Fin.last (D.ptSize h) : ℕ)) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul]
      norm_num
    rw [e1, e2, e4, one_mul]
  · intro j _ hj
    have hj' : (j : ℕ) < D.ptSize h := by
      have h1 := j.2
      have h2 : (j : ℕ) ≠ D.ptSize h := fun e => hj (Fin.ext (by simp [e]))
      omega
    have e3 : (D.ptMatN (h ++ [(1, ζ)]) (D.ptSize h + 1)) (Fin.last _) j = 0 := by
      simp only [D.ptMatN, Fin.val_last]
      exact PBD.ptEntry_app_row ζ h j hj'
    rw [e3]
    simp
  · intro hn
    exact absurd (Finset.mem_univ _) hn
end
end Formalism.FourierDecayAlt.P.PBI
namespace Formalism.FourierDecayAlt.P
open Finset Formalism.QuantumDeterminants Formalism.FourierDecayAlt
end Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P.PBI
open Finset MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
end
end Formalism.FourierDecayAlt.P.PBI
namespace Formalism.FourierDecayAlt.P
open Finset Formalism.QuantumDeterminants Formalism.FourierDecayAlt
end Formalism.FourierDecayAlt.P
end

set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (TT : ℝ) (ζ : ℂ) (h : C.LPt) (n : ℕ) (hh : D.IsLocPt h n) :
    Top.wPt TT n (h ++ [(1, ζ)]) = Complex.normSq ζ / (Complex.normSq ζ - TT) := by
  have hs : D.ptSize h = n := hh.2
  have hd : (D.ptMatN h n).det ≠ 0 := det_ptMatN_ne h n hh
  have hn : D.ptMatN (h ++ [(1, ζ)]) n = D.ptMatN h n := by
    ext a b
    subst hs
    exact PBD.ptEntry_app_lt ζ h a b a.2 b.2
  have hn1 : (D.ptMatN (h ++ [(1, ζ)]) (n + 1)).det = ζ * (D.ptMatN h n).det := by
    subst hs
    exact det_ptMatN_append_eq_mul h ζ
  have hq : Complex.normSq (D.ptMatN h n).det ≠ 0 := by
    rwa [Ne, Complex.normSq_eq_zero]
  simp only [Top.wPt, D.ptG, hn, hn1, Complex.normSq_mul]
  rw [show Complex.normSq ζ * Complex.normSq (D.ptMatN h n).det - TT * Complex.normSq (D.ptMatN h n).det =
      (Complex.normSq ζ - TT) * Complex.normSq (D.ptMatN h n).det by ring]
  exact mul_div_mul_right _ _ hq
end Formalism.FourierDecayAlt.P.PBI
