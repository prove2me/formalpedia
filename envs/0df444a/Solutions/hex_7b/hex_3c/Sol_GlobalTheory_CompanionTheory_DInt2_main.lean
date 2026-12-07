-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:23:20.875614+00:00
-- url     : https://prove2.me/submissions/203babf9-3531-4933-ae6a-6313290d34ba

import Mathlib
import Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_1a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentOfParts
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_63.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmicStatement
import Definitions.hex_04.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBoundsStatement
import Definitions.hex_bb.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBoundStatement
import Definitions.hex_f3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondWeightIntegralBound
import Theorems.hex_89.hex_44.Thm_GlobalTheory_CompanionTheory_DInt2_inn_bound
import Theorems.hex_cc.hex_03.Thm_GlobalTheory_CompanionTheory_DInt2_inn_meas
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_CompanionTheory_DInt2_measurable_w0_of_three_le
import Theorems.hex_34.hex_6a.Thm_GlobalTheory_CompanionTheory_DInt2_measurable_Lt
import Theorems.hex_3e.hex_4e.Thm_GlobalTheory_CompanionTheory_DInt2_bound2
import Theorems.hex_30.hex_81.Thm_GlobalTheory_CompanionTheory_DInt2_vanish2
import Theorems.hex_c1.hex_f6.Thm_GlobalTheory_CompanionTheory_DInt2_maj_nonneg
import Theorems.hex_6c.hex_31.Thm_GlobalTheory_CompanionTheory_PerUAssembled_ae_det_ne_zero
import Theorems.hex_73.hex_be.Thm_GlobalTheory_T_weight_majorant_bound
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3.LR Ad3.LR.DTr Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2
namespace GlobalTheory.CompanionTheory.DInt2
theorem _root_.solution : Ad3.LR.B.MajScaled → Ad3.LR.DInt2 := by
  intro hMS k hk v v' a b c d Φ g
  obtain ⟨N, hN⟩ := hMS k hk 1 one_pos
  obtain ⟨C3, hC3⟩ := hN N le_rfl
  have hint := (hC3 (1 / 2) 1 (by norm_num) one_ne_zero).1
  obtain ⟨C1, hC1, hb⟩ := bound2 k hk v v' a b c d
  obtain ⟨C2, hm⟩ := GlobalTheory.T.weight_majorant_bound k hk
  obtain ⟨C4, hi⟩ := inn_bound N Φ g
  have hmeas : AEStronglyMeasurable (fun h : M22 => Lt v a b (Lt v' c d (w0 k)) h * inn Φ g (Matrix.of h)) volume :=
    ((measurable_Lt v a b (measurable_Lt v' c d (measurable_w0_of_three_le k hk))).aestronglyMeasurable).mul (inn_meas Φ g)
  refine Integrable.mono' (hint.const_mul (C1 * |C4| * |C2|)) hmeas ?_
  filter_upwards [GlobalTheory.CompanionTheory.PerUAssembled.ae_det_ne_zero] with h hdet
  have hmn := maj_nonneg k N (1 / 2) 1 h
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · rw [vanish2 k v v' a b c d h hneg, zero_mul, norm_zero]
    positivity
  · rw [norm_mul]
    have hden : 0 < (1 + ‖h‖) ^ N * (1 + ‖Ad3.LR.B.eta h‖) ^ N := by positivity
    have hI := hi h hdet
    have hB := hb h hpos
    have hM := hm N h hpos
    set Den := (1 + ‖h‖) ^ N * (1 + ‖Ad3.LR.B.eta h‖) ^ N with hDen
    set J := |(Matrix.of h).det|⁻¹ with hJ
    set P := (1 + uu h) ^ 2 * ‖w0 k h‖ with hPdef
    have hP : 0 ≤ P := by positivity
    have hJ0 : 0 ≤ J := by positivity
    calc ‖Lt v a b (Lt v' c d (w0 k)) h‖ * ‖inn Φ g (Matrix.of h)‖
        ≤ (C1 * P) * (|C4| * J / Den) := by
          refine mul_le_mul hB (hI.trans ?_) (norm_nonneg _) (by positivity)
          gcongr
          exact le_abs_self _
      _ = C1 * |C4| * (P * J / Den) := by ring
      _ ≤ C1 * |C4| * (|C2| * Ad3.LR.B.maj k N (1 / 2) 1 h) := by
          refine mul_le_mul_of_nonneg_left (hM.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hmn
      _ = C1 * |C4| * |C2| * Ad3.LR.B.maj k N (1 / 2) 1 h := by ring
end GlobalTheory.CompanionTheory.DInt2
