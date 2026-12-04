-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AB.QA_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:04:05.116298+00:00
-- url     : https://prove2.me/submissions/8ebb1465-98d9-421a-8b3b-b688f2889e02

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
import Theorems.hex_0c.hex_0e.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_SB_comm_fnP
import Theorems.hex_01.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_SB_memZ
import Theorems.hex_76.hex_f1.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_star_SB
import Theorems.hex_b8.hex_92.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_int_Z
import Theorems.hex_02.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_adjPure
import Theorems.hex_34.hex_d9.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_SAB_closure
import Theorems.hex_d0.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_multAdj
import Theorems.hex_a7.hex_17.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_isFnP_of_CF
import Theorems.hex_70.hex_a2.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_isFnP_star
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AB
theorem _root_.solution {m : ℕ} (hD : JDecay P L j m) (hA : JAdj P L j m) {a : A P (DQ P)} {β : A P (DQ P)}
    (hβ : β ∈ Formalism.FourierDecayAlt.P.MAx3.I4.SB L) {s : A P (DQ P)} {g : Qp P.r P.TT → ℂ} (hs : CF s g)
    {W : List (A P (DQ P))} (hW : ∀ x ∈ W, x ∈ hatSet P L) {k : ℕ} (hkm : k + W.length ≤ m)
    (hsa : star s * a ∈ Z P L k) : QA L j a (β * s * W.prod) := by
  obtain ⟨Cβ, hβC⟩ := SAB_closure hTTp hL hLaw hβ
  obtain ⟨int1, -, eq1⟩ := multAdj hTTp hL hLaw hD hβC hs hW (by omega) (k := k) (by omega) hsa
  have hsβ : star β ∈ Formalism.FourierDecayAlt.P.MAx3.I4.SB L := star_SB hL hLaw hβ
  have hz : star (β * s) * a ∈ Z P L k := by
    rw [star_mul, ← SB_comm_fnP hL hLaw hsβ (isFnP_star hTTp hL hLaw (isFnP_of_CF hTTp hL hLaw hs)), mul_assoc]
    exact SB_memZ hTTp hL hLaw hsβ hsa
  have hp := adjPure hTTp hL hLaw hD hA W hW k hkm _ hz
  have hz2 : star (β * s * W.prod) * a ∈ Z P L (k + W.length) := by
    rw [star_mul, mul_assoc]; exact star_word_mem hTTp.le hL hLaw W hW hz
  refine ⟨int1, fun π => ?_, ?_⟩
  · have := int_Z hTTp hL hLaw hD (by omega) hz2 (W := []) (by simp) (by simp) π
    simpa [MAx2.R2.act_one] using this
  · rw [eq1, hp, star_mul (β * s) W.prod, mul_assoc]
end Formalism.FourierDecayAlt.P.MAx3.AB
