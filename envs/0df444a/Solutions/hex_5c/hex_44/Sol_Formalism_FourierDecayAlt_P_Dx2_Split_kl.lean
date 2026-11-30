-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.Split.kl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:02:11.611773+00:00
-- url     : https://prove2.me/submissions/ba50de16-c8bf-47dd-a22e-a4e797558605

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_8d.hex_2a.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_kl0
import Theorems.hex_d2.hex_a3.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_castM_mul
import Theorems.hex_4d.hex_d2.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_embG_mul
import Theorems.hex_0a.hex_cb.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_leviElement_mul
import Theorems.hex_cc.hex_2f.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_emb_muP
import Theorems.hex_47.hex_a0.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_emb_emb
import Theorems.hex_9b.hex_d7.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_upper_TUU
import Theorems.hex_f7.hex_d6.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_upper_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.Split
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx2.Split
theorem _root_.solution (x1 : U.RC k 1 (j + ρ)) (x : U.RC k j ρ) (u : G.UT j → ℂ) (y : B.Mat k ρ) :
    D.castM (by omega : 1 + (j + ρ) = (j + 1) + ρ)
        (U.Rn k 1 (j + ρ) x1 * U.embG k 1 (j + ρ) (U.Rn k j ρ x * U.muP k j ρ (G.upper u) * U.embG k j ρ y)) =
      U.Rn k (j + 1) ρ (TX x1 x) * U.muP k (j + 1) ρ (G.upper (TUU x1 u)) * U.embG k (j + 1) ρ y := by
  rw [embG_mul, embG_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, castM_mul, castM_mul, kl0, emb_muP _ (upper_det u),
    emb_emb, Matrix.mul_assoc (U.Rn k (j + 1) ρ (TX x1 x)), leviElement_mul, upper_TUU]
end Formalism.FourierDecayAlt.P.Dx2.Split
