-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.G.conjS_gL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:26:32.865409+00:00
-- url     : https://prove2.me/submissions/51df6c09-d83f-422c-810a-b7ff5445ff71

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
import Theorems.hex_b3.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_add
import Theorems.hex_8c.hex_6e.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_mul
import Theorems.hex_68.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx3_G_frame_mem_base
import Theorems.hex_cc.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx3_G_hat_Gs
import Theorems.hex_6a.hex_b8.Thm_Formalism_FourierDecayAlt_P_MAx3_G_D_comm
import Theorems.hex_33.hex_27.Thm_Formalism_FourierDecayAlt_P_MAx3_G_io_mul
import Theorems.hex_f8.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_gamma_power
import Theorems.hex_22.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_gamma_power_left
import Theorems.hex_3c.hex_77.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_gamma_power_mid
import Theorems.hex_84.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx3_G_rpow_neg_mul
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_Fr10_io_mul
import Theorems.hex_b4.hex_5f.Thm_Formalism_FourierDecayAlt_P_Fr3_io_mul
import Theorems.hex_72.hex_e3.Thm_Formalism_FourierDecayAlt_P_Fr5_io_mul
import Theorems.hex_8f.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr6_io_mul
import Theorems.hex_01.hex_c5.Thm_Formalism_FourierDecayAlt_P_Fr7_io_mul
import Theorems.hex_d6.hex_3d.Thm_Formalism_FourierDecayAlt_P_Fr8_io_mul
import Theorems.hex_24.hex_c8.Thm_Formalism_FourierDecayAlt_P_Wd11_io_mul
import Theorems.hex_b6.hex_42.Thm_Formalism_FourierDecayAlt_P_Wd6_io_mul
import Theorems.hex_74.hex_d5.Thm_Formalism_FourierDecayAlt_P_Wd8_io_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.G
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3.G
theorem _root_.solution {l : ℕ} {L : LevelData (A P (DQ P)) P.r} (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L)
    (w : List ℝ) (Y s : ℝ) (X : Qp P.r P.TT → Iota P w.length → ℂ) (hX : ∀ i, (fun q => X q i) ∈ smSub P.r P.TT)
    (q : Qp P.r P.TT) (b : Bool) (i : Iota P w.length) :
    LE.conjS (baseQ P) (gL P l L w Y) X s q (b, i) =
      wordModuleApply P (if b then io (L.Dbi * L.R0 ((Y : ℂ) + s)) + (frW P l L w).ee (Y : ℂ) * io (L.Di * L.Ahat ((Y : ℂ) + s))
        else io (L.Di * L.Ahat ((Y : ℂ) + s))) X q i := by
  have hM : LE.mulF (baseQ P) (fun x => x ^ s) X = wordModuleApply P (io (Gs P s)) X := by
    funext q' i'
    exact (apply_matrix_gamma_power P s X hX q' i').symm
  have hee : (frW P l L w).ee (Y : ℂ) ∈ BlockMatrixAlgebra P (Fin w.length) := (frame_mem_base P l hL (wordP w)).1 _
  obtain ⟨hA, hR⟩ := hat_Gs hTT hL s (Y : ℂ)
  obtain ⟨hDi, hDbi⟩ := D_comm hTT hL s
  unfold LE.conjS
  rw [hM]
  show (((Gq P q) ^ (-s) : ℝ) : ℂ) * wordModuleApply P (if b then g2 P l L w Y else g1 P L w Y) (wordModuleApply P (io (Gs P s)) X) q i = _
  rw [← apply_matrix_mul]
  cases b
  · simp only [Bool.false_eq_true, if_false, g1]
    have e : (io (L.Di * L.Ahat (Y : ℂ)) : SlopeTestRemainingChoices (Fin w.length) (A P (DQ P))) * io (Gs P s) =
        io (Gs P s) * io (L.Di * L.Ahat ((Y : ℂ) + s)) := by
      rw [← io_mul, ← io_mul, mul_assoc, hA, ← mul_assoc, hDi.eq, mul_assoc]
    rw [e, apply_matrix_gamma_power_left, ← mul_assoc, rpow_neg_mul _ _ (Gq_pos P q), one_mul]
  · simp only [if_true, g2]
    have e : (io (L.Dbi * L.R0 (Y : ℂ)) + (frW P l L w).ee (Y : ℂ) * io (L.Di * L.Ahat (Y : ℂ)) :
        SlopeTestRemainingChoices (Fin w.length) (A P (DQ P))) * io (Gs P s) =
        io (Gs P s) * io (L.Dbi * L.R0 ((Y : ℂ) + s)) +
          (frW P l L w).ee (Y : ℂ) * (io (Gs P s) * io (L.Di * L.Ahat ((Y : ℂ) + s))) := by
      rw [add_mul, mul_assoc, ← io_mul, ← io_mul, ← io_mul, ← io_mul, mul_assoc, hR, ← mul_assoc, hDbi.eq,
        mul_assoc, mul_assoc (L.Di), hA, ← mul_assoc L.Di, hDi.eq, mul_assoc]
    rw [e, apply_matrix_add, apply_matrix_gamma_power_left, apply_matrix_gamma_power_mid P s _ _ hee, ← mul_add, ← mul_assoc,
      rpow_neg_mul _ _ (Gq_pos P q), one_mul, apply_matrix_add]
end Formalism.FourierDecayAlt.P.MAx3.G
