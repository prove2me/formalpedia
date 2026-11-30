-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.Tower.towerExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:14:38.641126+00:00
-- url     : https://prove2.me/submissions/29e72be3-d01d-4907-92e0-63b4bf43cb5e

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
import Theorems.hex_85.hex_0e.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_Tower_lift_zL__81f92847f1b0
import Theorems.hex_84.hex_17.Thm_Formalism_FourierDecayAlt_P_Dx2_Tower_castM_lev_congr
import Theorems.hex_e6.hex_e4.Thm_Formalism_FourierDecayAlt_P_Dx2_Tower_castVec_liftVec_zero_level
import Theorems.hex_a5.hex_f3.Thm_Formalism_FourierDecayAlt_P_Dx2_Tower_castMat_levelEmbed_zero
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Dx2.Tower
theorem _root_.solution : Formalism.FourierDecayAlt.D.TowerExists := by
  intro k r Wp Wq _ _ _ _ S hW hW' hN
  refine ⟨⟨tower S, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · intro j hj
    cases j with
    | zero => exact castVec_liftVec_zero_level _ _
    | succ j => exact lift_zL' (min (j + 1) r) (j + 1) (r - (j + 1)) (by omega) (by omega) (by omega) S.z S.z_mem
  · intro j hj
    cases j with
    | zero => exact castVec_liftVec_zero_level _ _
    | succ j => exact lift_zL' (min (j + 1) r) (j + 1) (r - (j + 1)) (by omega) (by omega) (by omega) S.z' S.z'_mem
  · intro j hj y
    cases j with
    | zero => show S.π y = S.π _; rw [castMat_levelEmbed_zero]
    | succ j =>
      show S.π _ = S.π _
      rw [castM_lev_congr (min (j + 1) r) (j + 1) (r - (j + 1)) (by omega)]
  · intro j hj y
    cases j with
    | zero => show S.π' y = S.π' _; rw [castMat_levelEmbed_zero]
    | succ j =>
      show S.π' _ = S.π' _
      rw [castM_lev_congr (min (j + 1) r) (j + 1) (r - (j + 1)) (by omega)]
  · intro j hj
    cases j with
    | zero => exact ⟨hW, hW', hN⟩
    | succ j =>
      exact ⟨(wMeas_spec _ (zL_wb _ _ _ _ S.z_mem) (by rw [zL_Tz _ _ _ _ S.z_mem]; exact S.T_pos)).2,
        (wMeas_spec _ (zL_wb _ _ _ _ S.z'_mem) (by rw [zL_Tz _ _ _ _ S.z'_mem]; exact S.T'_pos)).2, rfl⟩
end Formalism.FourierDecayAlt.P.Dx2.Tower
