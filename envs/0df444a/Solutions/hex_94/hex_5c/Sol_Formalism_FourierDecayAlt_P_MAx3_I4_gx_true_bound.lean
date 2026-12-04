-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.gx_true_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:46:19.318671+00:00
-- url     : https://prove2.me/submissions/fff476e0-00f1-4e23-8178-1dbb98ea4377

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
import Theorems.hex_2f.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx3_G_gX_split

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
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution {l : ℕ} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (w : List ℝ) (Y : ℝ)
    (X : Qp P.r P.TT → Iota P w.length → ℂ) (q : Qp P.r P.TT) (i : Iota P w.length)
    (BA BR : Iota P w.length → Qp P.r P.TT → ℝ) (E D : ℝ) (hD : 0 ≤ D)
    (hR : ‖wordModuleApply P (io (L.Dbi * L.R0 (Y : ℂ))) X q i‖ * D ≤ BR i q)
    (hA : ∀ i', ‖gL P l L w Y X q (false, i')‖ * D ≤ BA i' q)
    (hP : ∀ i', ‖ptMat P ((frW P l L w).ee (Y : ℂ)) q i i'‖ ≤ |E|) :
    ‖gL P l L w Y X q (true, i)‖ * D ≤ BdF BA BR E (true, i) q := by
  rw [G.gX_split P hL w Y X q i]
  have h1 : ‖wordModuleApply P (io (L.Dbi * L.R0 (Y : ℂ))) X q i +
      ∑ i', ptMat P ((frW P l L w).ee (Y : ℂ)) q i i' * gL P l L w Y X q (false, i')‖ ≤
      ‖wordModuleApply P (io (L.Dbi * L.R0 (Y : ℂ))) X q i‖ +
        ∑ i', ‖ptMat P ((frW P l L w).ee (Y : ℂ)) q i i'‖ * ‖gL P l L w Y X q (false, i')‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i' _ => norm_mul _ _))
  have h2 : ∀ i', ‖ptMat P ((frW P l L w).ee (Y : ℂ)) q i i'‖ * ‖gL P l L w Y X q (false, i')‖ * D ≤
      |E| * BA i' q := fun i' => by
    rw [mul_assoc]
    exact mul_le_mul (hP i') (hA i') (mul_nonneg (norm_nonneg _) hD) (abs_nonneg _)
  calc _ ≤ (‖wordModuleApply P (io (L.Dbi * L.R0 (Y : ℂ))) X q i‖ +
        ∑ i', ‖ptMat P ((frW P l L w).ee (Y : ℂ)) q i i'‖ * ‖gL P l L w Y X q (false, i')‖) * D :=
        mul_le_mul_of_nonneg_right h1 hD
    _ = ‖wordModuleApply P (io (L.Dbi * L.R0 (Y : ℂ))) X q i‖ * D +
        ∑ i', ‖ptMat P ((frW P l L w).ee (Y : ℂ)) q i i'‖ * ‖gL P l L w Y X q (false, i')‖ * D := by
        rw [add_mul, Finset.sum_mul]
    _ ≤ BR i q + ∑ i', |E| * BA i' q := add_le_add hR (Finset.sum_le_sum fun i' _ => h2 i')
    _ = BdF BA BR E (true, i) q := by simp only [BdF, if_true, Finset.mul_sum]
end Formalism.FourierDecayAlt.P.MAx3.I4
