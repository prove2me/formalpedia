-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.cd_Yv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:48:31.475668+00:00
-- url     : https://prove2.me/submissions/5f44b4d9-f261-4da4-9824-bb06ad57dc2d

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_93.hex_6d.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_cvec
import Theorems.hex_a5.hex_b3.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_xco
import Theorems.hex_5c.hex_6a.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_ysco
import Theorems.hex_b4.hex_6a.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_nco
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {r : ℕ} (T T' : ℝ) (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T')
  (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution {k : ℕ} (z' ν' : Fin (2 * r + k + 1) → ℂ) (i : (Fin r ⊕ Fin r) ⊕ Fin 2)
    (l : Fin (2 * r + k + 1)) :
    ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => Yv z' ν' T T' (Matrix.of Z) i l) Z0 := by
  rcases i with (b | b) | j
  · simp only [Yv]
    exact cd_cvec z' ν' (cd_xco T T' Z0 hT hT' hU b.castSucc) l
  · simp only [Yv]
    exact cd_cvec z' ν' (cd_ysco T T' Z0 hT hT' hU b) l
  · fin_cases j
    · simp only [Yv]
      exact cd_cvec z' ν' (cd_xco T T' Z0 hT hT' hU (Fin.last r)) l
    · simp only [Yv]
      exact cd_cvec z' ν' (cd_nco T T' Z0 hT hT' hU) l
end Formalism.FourierDecayAlt.P.PBI.Sm
