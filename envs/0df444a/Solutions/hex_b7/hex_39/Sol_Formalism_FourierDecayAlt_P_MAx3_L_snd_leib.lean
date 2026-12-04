-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.L.snd_leib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:23:22.803594+00:00
-- url     : https://prove2.me/submissions/883abd45-5d58-40f5-82b2-b0b43e3a9d01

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
import Theorems.hex_2b.hex_8f.Thm_Formalism_FourierDecayAlt_P_MAx3_G_op_sum_apply
import Theorems.hex_ec.hex_42.Thm_Formalism_FourierDecayAlt_P_MAx3_G_op_mul_apply
import Theorems.hex_d5.hex_f6.Thm_Formalism_FourierDecayAlt_P_MAx3_G_Gpow_mul_neg
import Theorems.hex_8d.hex_6f.Thm_Formalism_FourierDecayAlt_P_MAx3_L_Phiq_rpow
import Theorems.hex_53.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx3_L_isJ_unique
import Theorems.hex_05.hex_c0.Thm_Formalism_FourierDecayAlt_P_MAx3_L_psnd_mul
import Theorems.hex_8d.hex_f9.Thm_Formalism_FourierDecayAlt_P_MAx3_L_psnd_sum
import Theorems.hex_42.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx3_L_psnd_smul
import Theorems.hex_98.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx3_L_multiplierPair_snd
import Theorems.hex_5f.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx3_L_mulOp_apply
import Theorems.hex_35.hex_d5.Thm_Formalism_FourierDecayAlt_P_MAx3_L_isJ_const_mul
import Theorems.hex_b8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx3_L_real_pow_conj
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_f1.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_isJ_sum
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3.L
theorem _root_.solution (x : (DQ P).Pr) (c : ℕ → (DQ P).Pr) (d : ℕ) (σ : ℝ) (hc2 : ∀ k, (c k).2.unop ∈ okSub P)
    (hconj : ∀ s : ℝ, (DQ P).fnP (G.Gpow P (-s)) (G.Gpow P (-s)) * x * (DQ P).fnP (G.Gpow P s) (G.Gpow P s) =
      ∑ k ∈ Finset.range (d + 1), (((σ * s : ℝ) : ℂ) ^ k) • c k)
    (φ : ℝ → ℝ) (hφ : LE.SmoothLog φ) (f : SmQ P.r P.TT) :
    Phi P φ 0 * asS P (x.2.unop f) = ∑ p ∈ Finset.range (d + 1), ((σ : ℂ) ^ p) • (c p).2.unop (Phi P φ p * f) := by
  have hGG : ∀ s, G.Gpow P s * G.Gpow P (-s) = 1 := G.Gpow_mul_neg P
  refine isJ_unique P (F := fun ψ => Phi P ψ 0 * asS P (x.2.unop f))
    (F' := fun ψ => ∑ p ∈ Finset.range (d + 1), ((σ : ℂ) ^ p) • (c p).2.unop (Phi P ψ p * f))
    (isJ_const_mul P 0 _) (isJ_sum P _ _ fun p _ => isJ_smul P _ (hc2 p _ (isJ_const_mul P p f))) (fun s => ?_) φ hφ
  have h1 : G.Gpow P s * asS P (x.2.unop f) =
      ∑ k ∈ Finset.range (d + 1), (((σ * s : ℝ) : ℂ) ^ k) • asS P ((c k).2.unop (G.Gpow P s * f)) := by
    have := congrArg (fun y : (DQ P).Pr => asS P (y.2.unop (G.Gpow P s * f))) (hconj s)
    simp only [asS, psnd_mul, multiplierPair_snd, psnd_sum, psnd_smul, real_pow_conj, G.op_mul_apply, G.op_sum_apply,
      mulOp_apply, LinearMap.smul_apply] at this
    rw [← mul_assoc, mul_comm (G.Gpow P (-s)), hGG, one_mul] at this
    exact this
  show G.Gpow P s * asS P (x.2.unop f) = _
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : (c p).2.unop ((((s : ℂ) ^ p) • G.Gpow P s) * f) = ((s : ℂ) ^ p) • (c p).2.unop (G.Gpow P s * f) := by
    rw [smul_mul_assoc]; exact ((c p).2.unop).map_smul _ _
  rw [Phiq_rpow, e, smul_smul]
  simp only [asS]
  congr 1; push_cast; ring
end Formalism.FourierDecayAlt.P.MAx3.L
