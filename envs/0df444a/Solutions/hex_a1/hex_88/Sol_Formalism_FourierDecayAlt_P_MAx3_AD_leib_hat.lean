-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AD.leib_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:32:12.731688+00:00
-- url     : https://prove2.me/submissions/7d01fd01-5aa6-4f87-8fd0-ec094b559902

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
import Theorems.hex_cf.hex_dd.Thm_Formalism_FourierDecayAlt_P_MAx3_G_conj_hat
import Theorems.hex_2a.hex_c1.Thm_Formalism_FourierDecayAlt_P_MAx3_G_Ahat_poly
import Theorems.hex_83.hex_63.Thm_Formalism_FourierDecayAlt_P_MAx3_G_raising_operator_polynomial
import Theorems.hex_bf.hex_ab.Thm_Formalism_FourierDecayAlt_P_MAx3_L_hats_mem_jet_algebra
import Theorems.hex_54.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx3_L_conj_hatv
import Theorems.hex_f8.hex_40.Thm_Formalism_FourierDecayAlt_P_MAx3_L_Ahatv_poly
import Theorems.hex_80.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx3_L_raising_variant_polynomial
import Theorems.hex_94.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx3_L_leib_gen
import Theorems.hex_16.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_mem_hatSet
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r}
variable (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTT hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AD
theorem _root_.solution {X : A P (DQ P)} (hX : X ∈ hatSet P L) {φ : ℝ → ℝ} (hφ : LE.SmoothLog φ) :
    ∃ (d : ℕ) (σ : ℝ) (a : ℕ → A P (DQ P)), (∀ k, a k ∈ Submodule.span ℂ (hatSet P L)) ∧
      X * Ph P φ = ∑ p ∈ Finset.range (d + 1), sc P (DQ P) (Fq P φ p) * (((σ : ℂ) ^ p) • a p) := by
  have hspan : ∀ (F : ℂ → A P (DQ P)) (y : ℂ) (d : ℕ), (∀ t, F t ∈ hatSet P L) →
      Submodule.span ℂ (Set.range fun n : Fin (d + 1) => F (y + n)) ≤ Submodule.span ℂ (hatSet P L) :=
    fun F y d hF => Submodule.span_le.2 (by rintro _ ⟨n, rfl⟩; exact Submodule.subset_span (hF _))
  rcases mem_hatSet.1 hX with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨a, ha, e⟩ := leib_gen P L.Ahat y 1 P.r (G.Ahat_poly P L y)
      (fun s => by rw [(G.conj_hat hTT hL s y).1]; congr 1; push_cast; ring)
      (fun t => (hats_mem_jet_algebra hL t).1) φ hφ
    exact ⟨P.r, 1, a, fun k => hspan L.Ahat y P.r (fun t => mem_hatSet.2 (Or.inl ⟨t, rfl⟩)) (ha k), e⟩
  · obtain ⟨a, ha, e⟩ := leib_gen P L.R0 y 1 (P.r + 1) (G.raising_operator_polynomial P L y)
      (fun s => by rw [(G.conj_hat hTT hL s y).2]; congr 1; push_cast; ring)
      (fun t => (hats_mem_jet_algebra hL t).2.1) φ hφ
    exact ⟨P.r + 1, 1, a, fun k => hspan L.R0 y (P.r + 1) (fun t => mem_hatSet.2 (Or.inr (Or.inl ⟨t, rfl⟩))) (ha k), e⟩
  · obtain ⟨a, ha, e⟩ := leib_gen P L.Ahatv y (-1) P.r (Ahatv_poly P L y)
      (fun s => by rw [(conj_hatv hTT hL s y).1]; congr 1; push_cast; ring)
      (fun t => (hats_mem_jet_algebra hL t).2.2.1) φ hφ
    exact ⟨P.r, -1, a, fun k => hspan L.Ahatv y P.r
      (fun t => mem_hatSet.2 (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)))) (ha k), e⟩
  · obtain ⟨a, ha, e⟩ := leib_gen P L.R0v y (-1) (P.r + 1) (raising_variant_polynomial P L y)
      (fun s => by rw [(conj_hatv hTT hL s y).2]; congr 1; push_cast; ring)
      (fun t => (hats_mem_jet_algebra hL t).2.2.2) φ hφ
    exact ⟨P.r + 1, -1, a, fun k => hspan L.R0v y (P.r + 1)
      (fun t => mem_hatSet.2 (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩)))) (ha k), e⟩
end Formalism.FourierDecayAlt.P.MAx3.AD
