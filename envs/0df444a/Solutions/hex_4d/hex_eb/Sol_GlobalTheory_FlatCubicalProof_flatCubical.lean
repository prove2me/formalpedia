-- Prove2me | solution 1 for GlobalTheory.FlatCubicalProof.flatCubical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:22:27.357268+00:00
-- url     : https://prove2.me/submissions/6bbaf533-e391-4d22-9420-71b6c01b52e3

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodTorusFlatCoordsInverseStatement
import Definitions.hex_4c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFlatMapRealAnalyticStatement
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_fc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackFormStatement
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCoverStatement
import Definitions.hex_6d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCoverStatement
import Definitions.hex_cc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOneStatement
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositiveStatement
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormWedgePowerVanishesStatement
import Definitions.hex_8b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormFibreIntegralEqOneStatement
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatFormStatement
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontalStatement
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatStatement
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_30.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalMetricStatement
import Definitions.hex_90.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphismStatement
import Definitions.hex_34.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubicalStatement
import Definitions.hex_1e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidityStatement
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_c8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulActionStatement
import Definitions.hex_2c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatFormStatement
import Definitions.hex_c2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbitsStatement
import Definitions.hex_b6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCubicalStatement
import Theorems.hex_cb.hex_e6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SiegelReframe_theta_factor
import Theorems.hex_0e.hex_4d.Thm_GlobalTheory_T_exists_cubical_metric
import Theorems.hex_0c.hex_3b.Thm_GlobalTheory_T_exists_square_isomorphism
import Theorems.hex_9f.hex_68.Thm_GlobalTheory_T_flat_coords_symplectic_pullback_form
import Theorems.hex_18.hex_ef.Thm_GlobalTheory_T_flat_form_closed_on_cover
import Theorems.hex_6b.hex_c0.Thm_GlobalTheory_T_flat_form_fibre_integral_eq_one
import Theorems.hex_fd.hex_03.Thm_GlobalTheory_T_flat_form_kernel_horizontal
import Theorems.hex_77.hex_66.Thm_GlobalTheory_T_flat_form_mul_pull_zero_section
import Theorems.hex_bd.hex_34.Thm_GlobalTheory_T_flat_form_smooth_on_cover
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_T_flat_form_type_one_one
import Theorems.hex_3d.hex_5d.Thm_GlobalTheory_T_flat_form_vertical_negative_imag_positive
import Theorems.hex_4f.hex_2f.Thm_GlobalTheory_T_flat_form_wedge_power_vanishes
import Theorems.hex_fd.hex_65.Thm_GlobalTheory_T_metric_determined_by_curvature_zero_section
import Theorems.hex_0e.hex_30.Thm_GlobalTheory_T_period_flat_map_real_analytic
import Theorems.hex_d2.hex_c6.Thm_GlobalTheory_T_period_map_rigidity
import Theorems.hex_10.hex_c2.Thm_GlobalTheory_T_period_map_symplectic_transform
import Theorems.hex_a1.hex_99.Thm_GlobalTheory_T_period_torus_flat_coords_inverse
import Theorems.hex_63.hex_7d.Thm_GlobalTheory_T_rational_symplectic_preserves_orbits
import Theorems.hex_96.hex_41.Thm_GlobalTheory_T_siegel_action_is_mul_action
import Theorems.hex_f7.hex_e7.Thm_GlobalTheory_T_siegel_action_preserves_flat_form
import Theorems.hex_42.hex_ee.Thm_GlobalTheory_T_siegel_period_map_simply_connected
import Theorems.hex_05.hex_ea.Thm_GlobalTheory_T_square_iso_isometry_cubical
import Theorems.hex_cb.hex_92.Thm_GlobalTheory_T_theta_metric_chern_flat
import Theorems.hex_bf.hex_0e.Thm_GlobalTheory_T_translation_preserves_flat_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatCubicalProof
namespace GlobalTheory.FlatCubicalProof
theorem _root_.solution : FlatCubical := by
  intro g
  refine ⟨fun E _ _ _ B τ hτ => ⟨?_, ?_, GlobalTheory.T.period_map_rigidity hτ⟩, ?_⟩
  · exact ⟨GlobalTheory.T.period_torus_flat_coords_inverse hτ, (GlobalTheory.T.period_flat_map_real_analytic hτ).1, (GlobalTheory.T.period_flat_map_real_analytic hτ).2, fun γ => ⟨(GlobalTheory.T.period_map_symplectic_transform hτ γ).1,
      (GlobalTheory.T.period_map_symplectic_transform hτ γ).2.1, (GlobalTheory.T.period_map_symplectic_transform hτ γ).2.2, fun P hP => GlobalTheory.T.flat_coords_symplectic_pullback_form hτ γ P hP⟩,
      GlobalTheory.T.flat_form_smooth_on_cover hτ, GlobalTheory.T.flat_form_closed_on_cover hτ, GlobalTheory.T.flat_form_type_one_one hτ, (GlobalTheory.T.flat_form_vertical_negative_imag_positive hτ).1, (GlobalTheory.T.flat_form_vertical_negative_imag_positive hτ).2, (GlobalTheory.T.flat_form_mul_pull_zero_section hτ).1,
      (GlobalTheory.T.flat_form_mul_pull_zero_section hτ).2, GlobalTheory.T.flat_form_wedge_power_vanishes hτ, GlobalTheory.T.flat_form_fibre_integral_eq_one hτ, GlobalTheory.T.translation_preserves_flat_form hτ, (GlobalTheory.T.flat_form_kernel_horizontal hτ).1, (GlobalTheory.T.flat_form_kernel_horizontal hτ).2⟩
  · intro j r hj hs hr hp
    refine ⟨GlobalTheory.T.exists_cubical_metric hτ j r hj hs hr hp, fun h h' hh hh' => ?_, fun n =>
      ⟨GlobalTheory.T.exists_square_isomorphism hτ j r hj hs hr hp n, fun h φ hh hφ => GlobalTheory.T.square_iso_isometry_cubical hτ j r hj hs hr hp n h φ hh hφ⟩⟩
    refine GlobalTheory.T.metric_determined_by_curvature_zero_section hτ j h h' hh.1 hh'.1 (fun P hP v w => ?_) (fun b hb => ?_)
    · have e1 := hh.2.1 P hP v w
      have e2 := hh'.2.1 P hP v w
      linarith
    · have e1 := hh.2.2 b hb
      have e2 := hh'.2.2 b hb
      have hne : ‖r b‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hr.2 b hb))
      exact mul_right_cancel₀ hne (e1.trans e2.symm)
  · refine ⟨(GlobalTheory.T.siegel_period_map_simply_connected g).1, (GlobalTheory.T.siegel_period_map_simply_connected g).2, (GlobalTheory.T.siegel_action_is_mul_action g).1, (GlobalTheory.T.siegel_action_is_mul_action g).2, fun γ =>
      ⟨(GlobalTheory.T.siegel_action_preserves_flat_form g γ).1, (GlobalTheory.T.siegel_action_preserves_flat_form g γ).2.1, (GlobalTheory.T.siegel_action_preserves_flat_form g γ).2.2, GlobalTheory.T.rational_symplectic_preserves_orbits g γ⟩, ?_⟩
    exact ⟨_, _, (theta_factor (GlobalTheory.T.siegel_period_map_simply_connected g).1).1, (GlobalTheory.T.theta_metric_chern_flat (GlobalTheory.T.siegel_period_map_simply_connected g).1).1,
      (GlobalTheory.T.theta_metric_chern_flat (GlobalTheory.T.siegel_period_map_simply_connected g).1).2⟩
end GlobalTheory.FlatCubicalProof
