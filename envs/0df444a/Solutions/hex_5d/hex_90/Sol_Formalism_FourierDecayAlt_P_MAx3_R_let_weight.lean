-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.let_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:22:38.12801+00:00
-- url     : https://prove2.me/submissions/00d91ad3-89c9-436d-92ec-363d94848387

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
import Theorems.hex_7c.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_bounds
import Theorems.hex_56.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx3_R_psR_bounds
import Theorems.hex_a5.hex_1f.Thm_Formalism_FourierDecayAlt_P_MAx3_R_pow_le_exp
import Theorems.hex_66.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx3_R_csR_pos
import Theorems.hex_b7.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_flip
import Theorems.hex_8d.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phi_bounds
import Theorems.hex_64.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx3_R_csR_flip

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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (x0R q0R : ℝ → ℝ) (L Y H : ℝ) (hL2 : 2 < L) (v : List (Letter ℂ S)) (la : Letter ℂ S)
    (e e' : Ix S) (he : ∀ x, x ≠ la.intersection_update_fsHerm_neg_one → e x = e' x) (hea : e la.intersection_update_fsHerm_neg_one = 0) (he'a : e' la.intersection_update_fsHerm_neg_one ≠ 0)
    (hnd : (v.map Letter.intersection_update_fsHerm_neg_one).Nodup) (hla : la ∈ v)
    (hpos : ∀ b ∈ v, 0 < x0R b.pt.re ∧ 0 < x0R (b.pt.re + 1) ∧ 0 < q0R b.pt.re)
    (hord : v.Pairwise fun b c => L ≤ b.pt.re - c.pt.re) (hfarY : ∀ b ∈ v, L ≤ Y - b.pt.re)
    (hlen : (v.length : ℝ) ≤ L) (hY0 : 0 < x0R Y) (hY1 : 0 < x0R (Y + 1)) (hqY : 0 < q0R Y)
    (hH : q0R la.pt.re / (x0R la.pt.re * x0R (la.pt.re + 1)) ≤ H * (q0R Y / (x0R Y * x0R (Y + 1)))) (hH0 : 0 ≤ H) :
    csR x0R q0R v e * (x0R Y * phR v e Y) ≤
      csR x0R q0R v e' * (q0R Y * psR v Y) / (x0R (Y + 1) * phR v e' (Y + 1)) * (Real.exp 8 * H) := by
  have hL : 2 ≤ L := hL2.le
  have hLpos : 0 < L := by linarith
  have hflip := csR_flip x0R q0R L hL la e e' he hea he'a v hnd hla hord hpos
  have hphf := phR_flip la e e' he hea he'a Y v hnd hla
  have hph1 := phR_bounds L hL v e' Y hfarY
  have hph2 := phR_bounds L hL v e' (Y + 1) fun b hb => by have := hfarY b hb; linarith
  have hps := psR_bounds L hL v Y hfarY
  have e2 : (1 + 2 / L) ^ v.length ≤ Real.exp 2 := pow_le_exp 2 _ L hLpos (by norm_num) hlen
  have e1 : (1 + 1 / L) ^ v.length ≤ Real.exp 1 := pow_le_exp 1 _ L hLpos (by norm_num) hlen
  have hK : ((1 + 2 / L) * (1 + 1 / L)) ^ v.length ≤ Real.exp 3 := by
    rw [mul_pow, show Real.exp 3 = Real.exp 2 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    exact mul_le_mul e2 e1 (by positivity) (by positivity)
  have hφ := phi_bounds L (Y - la.pt.re) hL (hfarY la hla)
  have hcs : 0 < csR x0R q0R v e' := csR_pos x0R q0R L hL v e' hord hpos
  have hHa : 0 < q0R la.pt.re / (x0R la.pt.re * x0R (la.pt.re + 1)) := by
    obtain ⟨a1, a2, a3⟩ := hpos la hla; exact div_pos a3 (mul_pos a1 a2)
  have hp2 : 0 < phR v e' (Y + 1) := by linarith [hph2.1]
  have hp1 : 0 < phR v e' Y := by linarith [hph1.1]
  rw [hphf]

  have step1 : csR x0R q0R v e * (x0R Y * (phR v e' Y * ((Y - la.pt.re) / (Y - la.pt.re - 1)))) ≤
      csR x0R q0R v e' * (q0R la.pt.re / (x0R la.pt.re * x0R (la.pt.re + 1))) * Real.exp 3 *
        (x0R Y * (phR v e' Y * (1 + 2 / L))) := by
    apply mul_le_mul _ _ (mul_nonneg hY0.le (mul_nonneg hp1.le (by linarith [hφ.1])))
      (mul_nonneg (mul_nonneg hcs.le hHa.le) (Real.exp_pos 3).le)
    · calc csR x0R q0R v e ≤ csR x0R q0R v e' * (q0R la.pt.re / (x0R la.pt.re * x0R (la.pt.re + 1))) *
            ((1 + 2 / L) * (1 + 1 / L)) ^ v.length := hflip
        _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ.2 hp1.le) hY0.le
  refine step1.trans ?_
  have hq : q0R la.pt.re / (x0R la.pt.re * x0R (la.pt.re + 1)) * (x0R Y * x0R (Y + 1)) ≤ H * q0R Y := by
    have := mul_le_mul_of_nonneg_right hH (by positivity : (0 : ℝ) ≤ x0R Y * x0R (Y + 1))
    rwa [show H * (q0R Y / (x0R Y * x0R (Y + 1))) * (x0R Y * x0R (Y + 1)) = H * q0R Y by field_simp] at this
  have h2L : 1 + 2 / L ≤ Real.exp 1 := by
    have : 2 / L ≤ 1 := by rw [div_le_one hLpos]; exact hL
    have := Real.add_one_le_exp 1; linarith

  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have he8 : Real.exp 8 = Real.exp 3 * Real.exp 1 * Real.exp 2 * Real.exp 2 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  have hpe : phR v e' Y * phR v e' (Y + 1) ≤ Real.exp 2 * Real.exp 2 :=
    mul_le_mul (hph1.2.trans e2) (hph2.2.trans e2) hp2.le (by positivity)
  calc csR x0R q0R v e' * (q0R la.pt.re / (x0R la.pt.re * x0R (la.pt.re + 1))) * Real.exp 3 *
        (x0R Y * (phR v e' Y * (1 + 2 / L))) * (x0R (Y + 1) * phR v e' (Y + 1))
      = csR x0R q0R v e' * Real.exp 3 * (1 + 2 / L) * (phR v e' Y * phR v e' (Y + 1)) *
          ((q0R la.pt.re / (x0R la.pt.re * x0R (la.pt.re + 1))) * (x0R Y * x0R (Y + 1))) := by ring
    _ ≤ csR x0R q0R v e' * Real.exp 3 * Real.exp 1 * (Real.exp 2 * Real.exp 2) * (H * q0R Y) := by
        gcongr
    _ ≤ csR x0R q0R v e' * (q0R Y * psR v Y) * (Real.exp 8 * H) := by
        rw [he8]
        have : q0R Y ≤ q0R Y * psR v Y := le_mul_of_one_le_right hqY.le hps.1
        have h0 : 0 ≤ csR x0R q0R v e' * (Real.exp 3 * Real.exp 1 * Real.exp 2 * Real.exp 2 * H) := by positivity
        nlinarith
end Formalism.FourierDecayAlt.P.MAx3.R
