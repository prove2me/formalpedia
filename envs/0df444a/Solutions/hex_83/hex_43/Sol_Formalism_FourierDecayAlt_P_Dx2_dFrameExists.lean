-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.dFrameExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:40:52.169523+00:00
-- url     : https://prove2.me/submissions/8895d9b7-0f86-49c0-9651-14e20e0ba29d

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
import Theorems.hex_3d.hex_80.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_cast_or_last
import Theorems.hex_7f.hex_b0.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_caseA
import Theorems.hex_02.hex_35.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_caseB
import Theorems.hex_a5.hex_bc.Thm_Formalism_FourierDecayAlt_P_Dx2_ptMatN_mono
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_Dx2_det_monomialMatrix_last
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.Dx2
theorem _root_.solution : Formalism.FourierDecayAlt.D.DFrameExists := by
  intro k r Wp Wq _ _ _ _ S ν' m₀ p hbase hp hG
  obtain ⟨π, d0, hd0, hP⟩ := ptMatN_mono p (r + 1) hp.2 hp.1
  by_cases hB : π (Fin.last r) = Fin.last r
  · have hsub : D.ptMatN p r = (C2.monoP π d0).submatrix Fin.castSucc Fin.castSucc := by
      rw [← hP]; ext a b; rfl
    have hG' : Tz k r S.z * Tz k r S.z' < Complex.normSq (d0 (Fin.last r)) := by
      unfold D.ptG at hG
      rw [hP, hsub, det_monomialMatrix_last π d0 hB, Complex.normSq_mul] at hG
      have h : 0 < Complex.normSq ((C2.monoP π d0).submatrix Fin.castSucc Fin.castSucc).det *
          (Complex.normSq (d0 (Fin.last r)) - Tz k r S.z * Tz k r S.z') := by linarith
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h1 | h1
      · linarith [h1.2]
      · exact absurd h1.1 (not_lt.2 (Complex.normSq_nonneg _))
    obtain ⟨γ, hγ, hZ, hF⟩ := Formalism.FourierDecayAlt.P.Dx2.DF.caseB S ν' m₀ hbase π d0 hd0 hB hG'
    exact ⟨γ, hγ, hZ.trans hP.symm, hF⟩
  · obtain ⟨a0, ha⟩ := (Formalism.FourierDecayAlt.P.Dx2.DF.cast_or_last (π (Fin.last r))).resolve_left hB
    have hbl : π.symm (Fin.last r) ≠ Fin.last r := by
      intro h; apply hB; conv_lhs => rw [← h]; rw [π.apply_symm_apply]
    obtain ⟨b0, hb0⟩ := (Formalism.FourierDecayAlt.P.Dx2.DF.cast_or_last (π.symm (Fin.last r))).resolve_left hbl
    have hb : π b0.castSucc = Fin.last r := by rw [← hb0, π.apply_symm_apply]
    obtain ⟨γ, hγ, hZ, hF⟩ := Formalism.FourierDecayAlt.P.Dx2.DF.caseA S ν' m₀ hbase π d0 hd0 a0 b0 ha hb
    exact ⟨γ, hγ, hZ.trans hP.symm, hF⟩
end Formalism.FourierDecayAlt.P.Dx2
