-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.Rad.uMap_rhoD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:56.129171+00:00
-- url     : https://prove2.me/submissions/daca1f4b-f8d8-4c9e-9c5a-b6f0d44c1af3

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
import Theorems.hex_22.hex_83.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_sum_left
import Theorems.hex_07.hex_04.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_fvec_cs
import Theorems.hex_3d.hex_80.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_cast_or_last
import Theorems.hex_a3.hex_e9.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_low_apply
import Theorems.hex_95.hex_ce.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_fvec_cs
import Theorems.hex_f3.hex_c2.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_fvec_last
import Theorems.hex_4d.hex_73.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_low_last
import Theorems.hex_3c.hex_43.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_Rad_low_last__47dc86fbeda5
import Theorems.hex_6a.hex_6a.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_rhoD_u
import Theorems.hex_bc.hex_ea.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_rhoD_alt
import Theorems.hex_5b.hex_4a.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_herm_zz_ne
import Theorems.hex_8e.hex_b2.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_left
import Theorems.hex_68.hex_b3.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_smul_left
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_67.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_left
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_2b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_fvec_last
import Theorems.hex_f4.hex_f9.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_smul_left
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P_Qx8_fvec_last
import Theorems.hex_fa.hex_5a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_left
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_e5.hex_d2.Thm_PI_StabPairsW_herm_sum_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.Rad
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
  {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hZ : Zhat k r D.z D.z' γ = C2.monoP w d) (hB : w (Fin.last r) = Fin.last r)
include hγ hd hZ hB
namespace Formalism.FourierDecayAlt.P.Dx2.Rad
theorem _root_.solution (x : C2.Lstidx w → ℂ) : C2.uMap k r D.z (rhoD γ hB d x) = (low w x)ᴴ := by
  ext a b
  rcases DF.cast_or_last b with hb | ⟨b', rfl⟩ <;> rcases DF.cast_or_last a with ha | ⟨a', rfl⟩
  · subst ha hb
    simp only [C2.uMap, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true, fvec_last, rhoD_alt D hγ hd hZ hB x]
    rw [div_self (herm_zz_ne D hγ hd hZ hB), Matrix.conjTranspose_apply, low_apply]
    simp
  · subst hb
    simp only [C2.uMap, Fin.val_castSucc, a'.isLt, dif_pos, fvec_last, rhoD_alt D hγ hd hZ hB x]
    rw [show (bvec (esI k r ⟨a'.val, a'.isLt⟩)) = DF.es k r a' from rfl, DF.h_w_es D.z_mem,
      Matrix.conjTranspose_apply, low_last' hB x]; simp
  · subst ha
    simp only [C2.uMap, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true, fvec_cs]
    rw [show DF.ee k r b' = uvD γ (Sum.inl b') from rfl, rhoD_u D hγ hd hZ hB x (Sum.inl b')]
    simp only [YD, DF.herm_sum_left, B2x4.herm_smul_left, DF.h_ee_w D.z_mem, mul_zero, Finset.sum_const_zero,
      zero_div]
    rw [Matrix.conjTranspose_apply, low_last x b']; simp
  · simp only [C2.uMap, Fin.val_castSucc, a'.isLt, dif_pos, fvec_cs]
    rw [show DF.ee k r b' = uvD γ (Sum.inl b') from rfl, rhoD_u D hγ hd hZ hB x (Sum.inl b'),
      show (bvec (esI k r ⟨a'.val, a'.isLt⟩)) = DF.es k r a' from rfl]
    simp only [YD, DF.herm_sum_left, B2x4.herm_smul_left, DF.h_ee_es, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
end Formalism.FourierDecayAlt.P.Dx2.Rad
