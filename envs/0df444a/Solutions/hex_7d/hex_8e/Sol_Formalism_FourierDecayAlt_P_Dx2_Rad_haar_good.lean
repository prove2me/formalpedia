-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.Rad.haar_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:40:41.643347+00:00
-- url     : https://prove2.me/submissions/ae353679-0003-4ea8-9072-ef0d864d372f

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
import Theorems.hex_46.hex_62.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_closedR
import Theorems.hex_a0.hex_d2.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_isUnit_G
import Theorems.hex_15.hex_d4.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_rhoF_spec
import Theorems.hex_2d.hex_81.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_coordMap_hermRep_leftInverse
import Theorems.hex_f3.hex_11.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_continuous_radial_phi
import Theorems.hex_ba.hex_a2.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_rhoF_meas
import Theorems.hex_6c.hex_94.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_Tl_mp
import Theorems.hex_27.hex_ee.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_Tr_mp
import Theorems.hex_e3.hex_50.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_left_shift
import Theorems.hex_4d.hex_f7.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_right_shift
import Theorems.hex_92.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x5_measurable_lmulM
import Theorems.hex_0f.hex_84.Thm_Formalism_FourierDecayAlt_P_B2x5_measurable_rmulF
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
variable {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hG : Good D γ w d)
include hγ hd hG
namespace Formalism.FourierDecayAlt.P.Dx2.Rad
theorem _root_.solution : B.IsHaarOn (C6.Rset γ) (Formalism.FourierDecayAlt.D.muR D γ w) := by
  have hR := Formalism.FourierDecayAlt.P.Dx2.OrbJ.closedR (isUnit_G hγ)
  have hm := rhoF_meas D hγ hd hG
  have hmu : Formalism.FourierDecayAlt.D.muR D γ w = (volume : Measure (C2.Lstidx w → ℂ)).map
      (fun x => (Matrix.of.symm (rhoF D γ w x) : Mt k r)) := rfl
  rw [hmu]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let S : Set (Mt k r) := {x | Matrix.of x ∈ C6.Rset γ}
    have hcl : IsClosed S := hR.closed
    show (Measure.map (fun x : C2.Lstidx w → ℂ => (Matrix.of.symm (rhoF D γ w x) : Mt k r)) volume) Sᶜ = 0
    rw [Measure.map_apply hm hcl.measurableSet.compl]
    have : (fun x : C2.Lstidx w → ℂ => (Matrix.of.symm (rhoF D γ w x) : Mt k r)) ⁻¹' Sᶜ = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not, S,
        Set.mem_setOf_eq, Equiv.apply_symm_apply]
      exact (rhoF_spec D hγ hd hG x).1
    rw [this, measure_empty]
  · intro a ha
    rw [Measure.map_map (B2x5.measurable_lmulM a) hm]
    have e : (lmulM a ∘ fun x : C2.Lstidx w → ℂ => (Matrix.of.symm (rhoF D γ w x) : Mt k r)) =
        (fun x => (Matrix.of.symm (rhoF D γ w x) : Mt k r)) ∘ Tl w (C2.uMap k r D.z a)ᴴ := by
      funext x
      simp only [Function.comp, lmulM, Equiv.apply_symm_apply]
      rw [left_shift D hγ hd hG ha x]; rfl
    have hL : (C2.uMap k r D.z a)ᴴ ∈ C2.LTset (r + 1) := (hG.lst _ ha).1
    rw [e, ← Measure.map_map hm (Tl_mp w _ hL).measurable, (Tl_mp w _ hL).map_eq]
  · intro a ha
    rw [Measure.map_map (B2x5.measurable_rmulF a) hm]
    have e : (B.rmulF a ∘ fun x : C2.Lstidx w → ℂ => (Matrix.of.symm (rhoF D γ w x) : Mt k r)) =
        (fun x => (Matrix.of.symm (rhoF D γ w x) : Mt k r)) ∘ Tr w (C2.uMap k r D.z a)ᴴ := by
      funext x
      simp only [Function.comp, B.rmulF, Equiv.apply_symm_apply]
      rw [right_shift D hγ hd hG ha x]; rfl
    have hL : (C2.uMap k r D.z a)ᴴ ∈ C2.LTset (r + 1) := (hG.lst _ ha).1
    rw [e, ← Measure.map_map hm (Tr_mp w _ hL).measurable, (Tr_mp w _ hL).map_eq]
  · intro K hK
    rw [Measure.map_apply hm hK.isClosed.measurableSet]
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_radial_phi D (w := w)).continuousOn
    refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall 0 C) ?_)
      (isCompact_closedBall (0 : C2.Lstidx w → ℂ) C).measure_lt_top
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have := hC _ hx
    rwa [coordMap_hermRep_leftInverse D hγ hd hG x] at this
  · intro h0
    have h1 : (Measure.map (fun x : C2.Lstidx w → ℂ => (Matrix.of.symm (rhoF D γ w x) : Mt k r)) volume)
        Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ] at h1
    exact (isOpen_univ.measure_pos (volume : Measure (C2.Lstidx w → ℂ)) Set.univ_nonempty).ne' h1
end Formalism.FourierDecayAlt.P.Dx2.Rad
