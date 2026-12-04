-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.part_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:13:11.204821+00:00
-- url     : https://prove2.me/submissions/bf0c6162-fdba-4ad1-ae9f-8df63957f6e6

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
import Theorems.hex_b7.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_Dabs_pos
import Theorems.hex_53.hex_63.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_poly_bound
import Theorems.hex_b7.hex_eb.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_piece_square_integrable
import Theorems.hex_f0.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_part_poly2
import Theorems.hex_53.hex_14.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_memLp_finsum
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  {lam : Fin (P.k + 2 * P.r + 1) → ℝ} {α β Lb : ℝ} {Ntot : ℕ}
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution (hH : Hyps P l L j lam α β Lb Ntot) (w : List ℝ) (hl : w.length < Ntot) (b : Bool)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ B : Iota P w.length → Qp P.r P.TT → ℝ, (∀ i, MemLp (B i) 2 (mu0 P.r P.TT)) ∧ (∀ i q, 0 ≤ B i q) ∧
      ∀ Y ∈ K, ∀ q i, ‖wordModuleApply P (io (if b then L.Dbi * L.R0 ((Y : ℝ) : ℂ) else L.Di * L.Ahat ((Y : ℝ) : ℂ)))
        (Xw P l L (ju P j) w) q i‖ * Dabs q ^ (w.length + 1) ≤ B i q := by
  have hTT : 0 ≤ P.TT := (mul_pos hH.1.1.T_pos hH.1.1.T'_pos).le
  obtain ⟨αc, hα⟩ := part_poly2 L b (Xw P l L (ju P j) w)
  obtain ⟨Λ, hΛ0, hΛ⟩ := poly_bound (P.r + 1) K hK
  have hnode : ∀ (m : Fin (P.r + 1 + 1)) (i : Iota P w.length), ∃ (C : ℝ) (F : Qp P.r P.TT → ℝ), 0 ≤ C ∧
      MemLp F 2 (mu0 P.r P.TT) ∧ (∀ q, 0 ≤ F q) ∧
      ∀ q, ‖wordModuleApply P (io (if b then L.Dbi * L.R0 ((m : ℕ) : ℂ) else L.Di * L.Ahat ((m : ℕ) : ℂ)))
        (Xw P l L (ju P j) w) q i‖ * Dabs q ^ (w.length + 1) ≤ C * F q :=
    fun m i => piece_square_integrable hH w hl ((m : ℕ) : ℂ) b i
  choose C F hC hF hF0 hb using hnode
  refine ⟨fun i q => Λ * ∑ m, C m i * F m i q, fun i => ?_, fun i q => ?_, fun Y hY q i => ?_⟩
  · exact (memLp_finsum _ _ fun m _ => (hF m i).const_mul (C m i)).const_mul Λ
  · exact mul_nonneg hΛ0 (Finset.sum_nonneg fun m _ => mul_nonneg (hC m i) (hF0 m i q))
  · have hD := pow_nonneg (Dabs_pos hTT q).le (w.length + 1)
    rw [hα]
    calc ‖∑ k : Fin (P.r + 1 + 1), ((Y : ℝ) : ℂ) ^ (k : ℕ) * αc k q i‖ * Dabs q ^ (w.length + 1)
        ≤ (Λ * ∑ m : Fin (P.r + 1 + 1), ‖∑ k : Fin (P.r + 1 + 1), ((m : ℕ) : ℂ) ^ (k : ℕ) * αc k q i‖) *
            Dabs q ^ (w.length + 1) := mul_le_mul_of_nonneg_right (hΛ (fun k => αc k q i) Y hY) hD
      _ = Λ * ∑ m : Fin (P.r + 1 + 1), ‖wordModuleApply P (io (if b then L.Dbi * L.R0 ((m : ℕ) : ℂ)
            else L.Di * L.Ahat ((m : ℕ) : ℂ))) (Xw P l L (ju P j) w) q i‖ * Dabs q ^ (w.length + 1) := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hα]
      _ ≤ Λ * ∑ m, C m i * F m i q :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hb m i q) hΛ0
end Formalism.FourierDecayAlt.P.MAx3.I4
