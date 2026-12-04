-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.Ctx.let_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:02:56.518243+00:00
-- url     : https://prove2.me/submissions/f1b2d5cf-84cd-4b61-9a87-42f244f845d9

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_c7.hex_50.Thm_Formalism_FourierDecayAlt_P_MAx3_R_sparse_bound
import Theorems.hex_77.hex_35.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ixOf_inj
import Theorems.hex_7f.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx3_R_dL_sparse
import Theorems.hex_b9.hex_25.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_let_entry
import Theorems.hex_20.hex_8a.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_weights_nonneg
import Theorems.hex_c7.hex_d3.Thm_Formalism_FourierDecayAlt_P_MAx2_plusWord_points
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
set_option maxHeartbeats 800000
namespace Formalism.FourierDecayAlt.P.MAx3.R
namespace Ctx
theorem _root_.solution (h : Ctx P l α β Lb Ntot w Y s) (q : Qp P.r P.TT) (v : Iota P w.length → ℂ) :
    ∑ i, dwW P l (Y :: w) q (true, i) * ‖∑ i', dL P w Y (Y + s) (ixOf P w.length i).1 (ixOf P w.length i').1
      (ixOf P w.length i).2 (ixOf P w.length i').2 * v i'‖ ^ 2 ≤
      Real.exp 14 * ∑ i', dwW P l (Y :: w) q (false, i') * ‖v i'‖ ^ 2 := by
  classical
  have hform : ∀ i, ∑ i', dL P w Y (Y + s) (ixOf P w.length i).1 (ixOf P w.length i').1
      (ixOf P w.length i).2 (ixOf P w.length i').2 * v i' =
      ∑ n ∈ (univ : Finset (Fin (wordP w).length)), ∑ i',
        (if (ixOf P w.length i).2 = (ixOf P w.length i').2 ∧
            ((ixOf P w.length i).1 ((wordP w).get n).intersection_update_fsHerm_neg_one = 0 ∧ (ixOf P w.length i').1 ((wordP w).get n).intersection_update_fsHerm_neg_one = 1 ∧
              ∀ b, b ≠ ((wordP w).get n).intersection_update_fsHerm_neg_one → (ixOf P w.length i).1 b = (ixOf P w.length i').1 b) then
          (((Y : ℂ) - ((wordP w).get n).pt)⁻¹ - (((Y + s : ℝ) : ℂ) - ((wordP w).get n).pt)⁻¹) *
            multS ((wordP w).take n) ((wordP w).get n).pt (ixOf P w.length i').1
        else 0) * v i' := by
    intro i
    simp_rw [dL_sparse, sum_mul]
    rw [sum_comm]
  simp_rw [hform]
  have hLpos : 0 < Lb := by linarith [h.hL2]
  refine sparse_bound (ι := Iota P w.length) (α := Fin (wordP w).length) univ
    (fun (n : Fin (wordP w).length) (i i' : Iota P w.length) => (ixOf P w.length i).2 = (ixOf P w.length i').2 ∧
      ((ixOf P w.length i).1 ((wordP w).get n).intersection_update_fsHerm_neg_one = 0 ∧ (ixOf P w.length i').1 ((wordP w).get n).intersection_update_fsHerm_neg_one = 1 ∧
        ∀ b, b ≠ ((wordP w).get n).intersection_update_fsHerm_neg_one → (ixOf P w.length i).1 b = (ixOf P w.length i').1 b))
    (fun n i i₁ i₂ h1 h2 => ixOf_inj P _ _ _ (Prod.ext (by
        funext b
        by_cases hb : b = ((wordP w).get n).intersection_update_fsHerm_neg_one
        · rw [hb, h1.2.2.1, h2.2.2.1]
        · rw [← h1.2.2.2 b hb, ← h2.2.2.2 b hb]) (h1.1.symm.trans h2.1)))
    (fun n i₁ i₂ i' h1 h2 => ixOf_inj P _ _ _ (Prod.ext (by
        funext b
        by_cases hb : b = ((wordP w).get n).intersection_update_fsHerm_neg_one
        · rw [hb, h1.2.1, h2.2.1]
        · rw [h1.2.2.2 b hb, h2.2.2.2 b hb]) (h1.1.trans h2.1.symm)))
    _ _ _ (fun _ _ => Real.exp 14 / Lb ^ 2)
    (fun i => (h.weights_nonneg q i).1) (fun i => (h.weights_nonneg q i).2) ?_ (fun _ _ => by positivity)
    (Real.exp 14) ?_ v
  · intro n _ i i' hPr
    exact h.let_entry q i i' n hPr.1 hPr.2.1 hPr.2.2.1 hPr.2.2.2
  · intro i'
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hwl : ((wordP w).length : ℝ) ≤ Lb := by
      have hwl' : (wordP w).length = w.length := by
        have := congrArg List.length (MAx2.plusWord_points w); simpa using this
      rw [hwl']
      have : (w.length : ℝ) + 1 ≤ Ntot := by exact_mod_cast h.hlen
      linarith [h.hNL]
    have h0 : (0 : ℝ) ≤ (wordP w).length := Nat.cast_nonneg _
    have hsq : ((wordP w).length : ℝ) * (wordP w).length ≤ Lb ^ 2 := by nlinarith
    calc ((wordP w).length : ℝ) * ((wordP w).length * (Real.exp 14 / Lb ^ 2))
        = ((wordP w).length * (wordP w).length) * Real.exp 14 / Lb ^ 2 := by ring
      _ ≤ Lb ^ 2 * Real.exp 14 / Lb ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos 14).le
      _ = Real.exp 14 := by field_simp
end Ctx
end Formalism.FourierDecayAlt.P.MAx3.R
