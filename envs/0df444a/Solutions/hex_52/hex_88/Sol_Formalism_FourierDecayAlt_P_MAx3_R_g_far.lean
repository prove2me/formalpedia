-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.g_far
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:23:43.524049+00:00
-- url     : https://prove2.me/submissions/5223de0d-f20c-419c-9855-5d6e54c89178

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
import Theorems.hex_56.hex_87.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ratF_two
import Theorems.hex_fb.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx3_R_resA_nonneg
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_ee.hex_8f.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_dist_b
import Theorems.hex_45.hex_93.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_deriv_bounds
import Theorems.hex_0b.hex_c3.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_resA_nonneg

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
open Finset
variable {k l : ℕ} {af bf ag bg : ℕ → ℝ} {α β : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (hk : 1 ≤ k) (hl1 : 1 ≤ l) (hlk : l ≤ k) (hαβ : α < β) (hg : Side k l ag bg α β) (T Z : ℝ)
    (hT1 : α + (β - α) / 3 ≤ T) (hT2 : T ≤ β - (β - α) / 3)
    (hZ : ∀ j ∈ Icc 1 (k - 1), 1 ≤ |Z - bg j|) :
    |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg Z| ≤ |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg T| *
      (1 + 6 * |Z - T| * (1 + |Z - T|) / (β - α)) := by
  have hI : 0 < β - α := by linarith
  have hTb : ∀ j ∈ Icc 1 (k - 1), T ≠ bg j := fun j hj e => by
    have := hg.dist_b hl1 hlk hαβ T hT1 hT2 j hj; rw [e, sub_self, abs_zero] at this; linarith
  have hZb : ∀ j ∈ Icc 1 (k - 1), Z ≠ bg j := fun j hj e => by
    have := hZ j hj; rw [e, sub_self, abs_zero] at this; linarith
  have htwo := ratF_two _ _ ag bg (Side.card hk) hg.inj T Z hTb hZb
  set S := ∑ j ∈ Icc 1 (k - 1), resA (Icc 1 k) (Icc 1 (k - 1)) ag bg j / (T - bg j) ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun j hj => div_nonneg (hg.resA_nonneg hk j hj) (sq_nonneg _)
  have hSd := hg.deriv_bounds hl1 hlk hαβ T hT1 hT2
  set d := |Z - T| with hd
  have hsum : |∑ j ∈ Icc 1 (k - 1), resA (Icc 1 k) (Icc 1 (k - 1)) ag bg j / ((Z - bg j) * (T - bg j))| ≤
      (1 + d) * S := by
    rw [hS, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have hA := hg.resA_nonneg hk j hj
    have hz1 := hZ j hj
    have hTbj : T - bg j ≠ 0 := sub_ne_zero.2 (hTb j hj)
    have htri : |T - bg j| ≤ (1 + d) * |Z - bg j| := by
      have h1 : |T - bg j| ≤ |T - Z| + |Z - bg j| := abs_sub_le T Z (bg j)
      have hTZ : |T - Z| = d := by rw [hd, abs_sub_comm]
      rw [hTZ] at h1
      have hd0 : 0 ≤ d := by rw [hd]; exact abs_nonneg _
      nlinarith
    rw [abs_div, abs_of_nonneg hA, abs_mul, div_le_iff₀ (by positivity)]
    have hsq : (T - bg j) ^ 2 = |T - bg j| ^ 2 := (sq_abs _).symm
    rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by rw [hsq]; positivity), hsq]
    have hp : 0 < |T - bg j| := abs_pos.2 hTbj
    calc resA (Icc 1 k) (Icc 1 (k - 1)) ag bg j * |T - bg j| ^ 2
        = resA (Icc 1 k) (Icc 1 (k - 1)) ag bg j * |T - bg j| * |T - bg j| := by ring
      _ ≤ resA (Icc 1 k) (Icc 1 (k - 1)) ag bg j * ((1 + d) * |Z - bg j|) * |T - bg j| := by gcongr
      _ = (1 + d) * resA (Icc 1 k) (Icc 1 (k - 1)) ag bg j * (|Z - bg j| * |T - bg j|) := by ring
  have hdiff : |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg Z - ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg T| ≤
      d * (1 + d) * (6 / (β - α) * |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg T|) := by
    rw [htwo, abs_mul, ← hd]
    have h1 : |1 + ∑ j ∈ Icc 1 (k - 1), resA (Icc 1 k) (Icc 1 (k - 1)) ag bg j / ((Z - bg j) * (T - bg j))| ≤
        (1 + d) * (1 + S) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]
      nlinarith [abs_nonneg (Z - T)]
    calc d * |1 + ∑ j ∈ Icc 1 (k - 1), resA (Icc 1 k) (Icc 1 (k - 1)) ag bg j / ((Z - bg j) * (T - bg j))|
        ≤ d * ((1 + d) * (1 + S)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ d * ((1 + d) * (6 / (β - α) * |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg T|)) := by
          gcongr
      _ = d * (1 + d) * (6 / (β - α) * |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg T|) := by ring
  have := abs_sub_abs_le_abs_sub (ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg Z) (ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg T)
  have e : |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg T| * (1 + 6 * d * (1 + d) / (β - α)) =
      |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg T| + d * (1 + d) * (6 / (β - α) * |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg T|) := by
    field_simp
  rw [e]
  linarith
end Formalism.FourierDecayAlt.P.MAx3.R
