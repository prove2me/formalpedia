-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx2.pd_thr_AB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:19:42.629367+00:00
-- url     : https://prove2.me/submissions/08299d29-6db1-4e60-b697-8f12d8e5ca84

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_c4.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZinvBound
import Definitions.hex_89.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SplLen
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_44.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellOrbitSet
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_ba.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiNormalization
import Definitions.hex_eb.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliUnderIntegral
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_21.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportFiniteClass
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx2
open Formalism.FourierDecayAlt.P.BetaSesquilinearity
open scoped ComplexOrder ComplexConjugate
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.JCx2
theorem _root_.solution (P0 : M.Par) (j : Fin (P0.r + 1)) (N : ℕ) (A : ℝ) (hA : P5.Auser P0 N + 1 ≤ A) :
    AB P0.k (P0.r - j) ≤ A - 1 - 2 * N := by
  unfold P5.Auser P5.nV at hA
  unfold AB
  have hr' : ((P0.r - (j : ℕ) : ℕ) : ℝ) ≤ P0.r := by exact_mod_cast Nat.sub_le _ _
  have hr0 : (0 : ℝ) ≤ ((P0.r - (j : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
  set n : ℝ := ((2 * P0.r + P0.k + 1 : ℕ) : ℝ) with hn
  have hnc : n = 2 * (P0.r : ℝ) + P0.k + 1 := by rw [hn]; push_cast; ring
  have hk0 : (0 : ℝ) ≤ P0.k := Nat.cast_nonneg _
  have hrr0 : (0 : ℝ) ≤ P0.r := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hn1 : 1 ≤ n := by rw [hnc]; linarith
  have h1 : 1 ≤ ((P0.r : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hbr : 0 ≤ (N : ℝ) * n ^ 2 + n ^ 3 := by positivity
  have h2 : 127 * ((N : ℝ) * n ^ 2 + n ^ 3) ≤ 127 * ((P0.r : ℝ) + 1) ^ 3 * ((N : ℝ) * n ^ 2 + n ^ 3) := by
    nlinarith
  have h3 : 2 * ((P0.k : ℝ) + ((P0.r - (j : ℕ) : ℕ) : ℝ)) * (((P0.r - (j : ℕ) : ℕ) : ℝ) + 1) ≤ 2 * n * n := by
    have a1 : (P0.k : ℝ) + ((P0.r - (j : ℕ) : ℕ) : ℝ) ≤ n := by rw [hnc]; linarith
    have a2 : ((P0.r - (j : ℕ) : ℕ) : ℝ) + 1 ≤ n := by rw [hnc]; linarith
    nlinarith
  have h4 : 2 * n * n + 1 + 2 * N ≤ 127 * ((N : ℝ) * n ^ 2 + n ^ 3) := by
    have b1 : n * n ≤ n ^ 3 := by nlinarith
    have b2 : (N : ℝ) ≤ N * n ^ 2 := le_mul_of_one_le_right hN0 (one_le_pow₀ hn1)
    nlinarith
  linarith
end Formalism.FourierDecayAlt.P.JCx2
