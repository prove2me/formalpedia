-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Z.QA_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:04:05.783753+00:00
-- url     : https://prove2.me/submissions/de26ffe3-a1c8-41ff-a9a7-496efef328f7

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
import Theorems.hex_f8.hex_c6.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_star_word_mem
import Theorems.hex_a3.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_isFnP_Ph
import Theorems.hex_c4.hex_51.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_isFnP_pow
import Theorems.hex_0c.hex_0e.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_SB_comm_fnP
import Theorems.hex_01.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_SB_memZ
import Theorems.hex_5d.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_star_more
import Theorems.hex_76.hex_f1.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_star_SB
import Theorems.hex_b8.hex_92.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_int_Z
import Theorems.hex_02.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_adjPure
import Theorems.hex_e8.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_CF_mul
import Theorems.hex_00.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_cf_Dbi
import Theorems.hex_34.hex_d9.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_SAB_closure
import Theorems.hex_d0.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_multAdj
import Theorems.hex_ad.hex_0c.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_cf_Ph
import Theorems.hex_b5.hex_a2.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_Z_CF_pow__c115bf267f33
import Theorems.hex_28.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_star_Ph
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_fc.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_one
import Theorems.hex_98.hex_ef.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_one
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt.P.RuleGD
open ComplexConjugate
open Formalism.FourierDecayAlt.P.MAx2.Jet (Phi)
open Formalism.FourierDecayAlt.P.MAx3.I4 (SB)
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.Z
theorem _root_.solution {m : ℕ} (hD : JDecay P L j m) (hA : JAdj P L j m) {a : A P (DQ P)} {N : ℕ} (hm : N + N ≤ m)
    (hsa : ∀ φ, admitted φ → Ph P φ * L.Di ^ N * a ∈ Z P L N) {β : A P (DQ P)} (hβ : β ∈ SB L) {φ : ℝ → ℝ} (hφ : admitted φ)
    {W : List (A P (DQ P))} (hW : ∀ x ∈ W, x ∈ hatSet P L) (hWl : W.length ≤ N) :
    QA L j a (β * (L.Dbi ^ N * Ph P φ) * W.prod) := by
  obtain ⟨-, -, -, h4, -, -⟩ := star_more hL hLaw
  obtain ⟨-, hDi, -, hDbi, -⟩ := fnP_D hL
  obtain ⟨Cβ, hβC⟩ := SAB_closure hTTp hL hLaw hβ
  have hs : CF (L.Dbi ^ N * Ph P φ) _ := CF_mul (CF_pow' (cf_Dbi hTTp.le hL) N) (cf_Ph hφ.1)
  have hstar : star (L.Dbi ^ N * Ph P φ) = Ph P φ * L.Di ^ N := by rw [star_mul, star_Ph, star_pow, h4]
  have hsa' : star (L.Dbi ^ N * Ph P φ) * a ∈ Z P L N := by rw [hstar]; exact hsa φ hφ
  obtain ⟨int1, -, eq1⟩ := multAdj hTTp hL hLaw hD hβC hs hW (hWl.trans (by omega)) (k := N) (by omega) hsa'
  have hsβ : star β ∈ SB L := star_SB hL hLaw hβ
  have hz : star (β * (L.Dbi ^ N * Ph P φ)) * a ∈ Z P L N := by
    rw [star_mul, ← SB_comm_fnP hL hLaw hsβ (by rw [hstar]; exact isFnP_mul (isFnP_Ph φ) (isFnP_pow hDi N)), mul_assoc]
    exact SB_memZ hTTp hL hLaw hsβ hsa'
  have hp := adjPure hTTp hL hLaw hD hA W hW N (by omega) _ hz
  have hz2 : star (β * (L.Dbi ^ N * Ph P φ) * W.prod) * a ∈ Z P L (N + W.length) := by
    rw [star_mul, mul_assoc]; exact star_word_mem hTTp.le hL hLaw W hW hz
  refine ⟨int1, fun π => ?_, ?_⟩
  · have := int_Z hTTp hL hLaw hD (by omega) hz2 (W := []) (by simp) (by simp) π
    simpa [MAx2.R2.act_one] using this
  · rw [eq1, hp, star_mul (β * (L.Dbi ^ N * Ph P φ)) W.prod, mul_assoc]
end Formalism.FourierDecayAlt.P.MAx3.Z
