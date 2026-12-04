-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I1.natDeg_wNum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:58:38.085134+00:00
-- url     : https://prove2.me/submissions/7aaf8f16-0882-4f23-843d-cc747b2c475a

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I1
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Polynomial
noncomputable section
variable (P : M.Par) (D : DAlg P.r)
namespace Formalism.FourierDecayAlt.P.MAx3.I1
theorem _root_.solution (π : M.Ty P) : (M.wNum P π).natDegree ≤ 2 * P.k := by
  unfold M.wNum M.qP
  refine natDegree_add_le_of_degree_le ?_ ?_
  · refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_prod_le _ _).trans ?_
    have hb : ∀ i ∈ Icc 1 P.k, ((X + C (1 / 2 + (P.u i : ℂ))) * (X + C (1 / 2 + (P.u' i : ℂ)))).natDegree ≤ 2 :=
      fun i _ => (natDegree_mul_le).trans (by rw [natDegree_X_add_C, natDegree_X_add_C])
    refine (Finset.sum_le_sum hb).trans ?_
    simp [mul_comm]
  · refine (natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun l hl => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_mul_le).trans ?_
    have h1 : (∏ j ∈ (Icc 1 (P.k - 1)).erase l, (X + C (M.rho P π j : ℂ))).natDegree ≤ P.k := by
      refine (natDegree_prod_le _ _).trans ?_
      calc ∑ j ∈ (Icc 1 (P.k - 1)).erase l, (X + C (M.rho P π j : ℂ)).natDegree
          = ∑ j ∈ (Icc 1 (P.k - 1)).erase l, 1 := Finset.sum_congr rfl fun j _ => natDegree_X_add_C _
        _ ≤ P.k := by
          simp only [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_erase_le).trans (by simp)
    have h2 : (∏ j ∈ (Icc 1 (P.k - 1)).erase l, (X + C ((M.rho P π j : ℂ) + 1))).natDegree ≤ P.k := by
      refine (natDegree_prod_le _ _).trans ?_
      calc ∑ j ∈ (Icc 1 (P.k - 1)).erase l, (X + C ((M.rho P π j : ℂ) + 1)).natDegree
          = ∑ j ∈ (Icc 1 (P.k - 1)).erase l, 1 := Finset.sum_congr rfl fun j _ => natDegree_X_add_C _
        _ ≤ P.k := by
          simp only [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_erase_le).trans (by simp)
    omega
end Formalism.FourierDecayAlt.P.MAx3.I1
