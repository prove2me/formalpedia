-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.PG.act_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:23:30.634248+00:00
-- url     : https://prove2.me/submissions/90e2c138-3363-4d47-968e-38941197a278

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
import Theorems.hex_d5.hex_f6.Thm_Formalism_FourierDecayAlt_P_MAx3_G_Gpow_mul_neg
import Theorems.hex_8d.hex_6f.Thm_Formalism_FourierDecayAlt_P_MAx3_L_Phiq_rpow
import Theorems.hex_53.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx3_L_isJ_unique
import Theorems.hex_bc.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_isJ_cm
import Theorems.hex_2c.hex_ad.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_Gs_conj_entry
import Theorems.hex_f1.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_isJ_sum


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3.PG
theorem _root_.solution (x : A P (DQ P)) (hx : x ∈ MAx2.Jet.TS P) (d : ℕ) (c : ℕ → A P (DQ P))
    (hconj : ∀ s : ℝ, G.Gs P (-s) * x * G.Gs P s = ∑ k ∈ Finset.range (d + 1), ((s : ℂ) ^ k) • c k)
    (f : M.Ty P → SmQ P.r P.TT) (φ : ℝ → ℝ) (hφ : LE.SmoothLog φ) (π : M.Ty P) :
    actA P x (fun π' => MAx2.Jet.Phi P φ 0 * f π') π =
      ∑ p ∈ Finset.range (d + 1), MAx2.Jet.Phi P φ p * actA P (c p) f π := by
  refine L.isJ_unique P (F := fun ψ => actA P x (fun π' => MAx2.Jet.Phi P ψ 0 * f π') π)
    (F' := fun ψ => ∑ p ∈ Finset.range (d + 1), MAx2.Jet.Phi P ψ p * actA P (c p) f π) ?_ ?_ ?_ φ hφ
  · show MAx2.Jet.IsJ P (fun ψ => ∑ π', MAx2.R2.Phi P (x π π') (MAx2.Jet.Phi P ψ 0 * f π'))
    exact MAx2.Jet.isJ_sum P _ _ fun π' _ => (hx π π') _ (isJ_cm P 0 (f π'))
  · exact MAx2.Jet.isJ_sum P _ _ fun p _ => isJ_cm P p _
  · intro s
    have hGG : G.Gpow P s * G.Gpow P (-s) = 1 := G.Gpow_mul_neg P s

    have he : ∀ π', G.Gpow P (-s) * MAx2.R2.Phi P (x π π') (G.Gpow P s * f π') =
        ∑ k ∈ Finset.range (d + 1), ((s : ℂ) ^ k) • MAx2.R2.Phi P (c k π π') (f π') := by
      intro π'
      have h1 := congrArg (fun y : A P (DQ P) => MAx2.R2.Phi P (y π π') (f π')) (hconj s)
      simp only [Gs_conj_entry, map_mul, Module.End.mul_apply] at h1
      rw [Matrix.sum_apply] at h1
      simp only [map_sum, Matrix.smul_apply, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h1
      exact h1
    show ∑ π', MAx2.R2.Phi P (x π π') (G.Gpow P s * f π') = ∑ p ∈ Finset.range (d + 1),
      MAx2.Jet.Phi P (fun x : ℝ => x ^ s) p * ∑ π', MAx2.R2.Phi P (c p π π') (f π')
    have he2 : ∀ π', MAx2.R2.Phi P (x π π') (G.Gpow P s * f π') =
        G.Gpow P s * ∑ k ∈ Finset.range (d + 1), ((s : ℂ) ^ k) • MAx2.R2.Phi P (c k π π') (f π') := by
      intro π'; rw [← he, ← mul_assoc, hGG, one_mul]
    simp only [he2, L.Phiq_rpow]
    rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.smul_sum, mul_smul_comm, smul_mul_assoc]
end Formalism.FourierDecayAlt.P.MAx3.PG
