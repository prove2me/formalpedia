-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_proof_6cde77c23446
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:53:33.520879+00:00
-- url     : https://prove2.me/submissions/34c5160d-dea6-4087-85e1-6b26a4dc4b02

import Mathlib
import Definitions.hex_f9.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaA
import Definitions.hex_eb.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaB
import Definitions.hex_c5.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Assembly
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
import Theorems.hex_21.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_dgPoly_eq_faafae08cfed
import Theorems.hex_14.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_integrable_mul_e3c8557730f0
import Theorems.hex_f0.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_continuous_evalPair_209f4c1a74d9
import Theorems.hex_b6.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_kappa_eq_37101aad3c01
import Theorems.hex_09.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_sphere_moment_0b5e81373369
import Theorems.hex_9a.hex_df.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_pushMomentPoly_eq_25595f624ad8
import Theorems.hex_6a.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_fibreMomentPoly_eq_7206128ce555
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_c0.hex_87.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurveForm_full_7c95dcead41c
import Theorems.hex_aa.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BlochOverlap_full_ec267ab24fb1
import Theorems.hex_72.hex_54.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_CompactPairCurveForm_full_ab5a86945a17
import Theorems.hex_fd.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_DiagonalLocalDVR_full_eb9b38852580
import Theorems.hex_47.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_DiagonalQuotient_full_4d8ca5a4d363
import Theorems.hex_cb.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_full_107b5af05785
import Theorems.hex_bf.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_full_baf55f91b851
import Theorems.hex_e2.hex_70.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_GHatIdentity_full_60b3351144c0
import Theorems.hex_cc.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_GKernelIdentity_full_72c043baa68f
import Theorems.hex_b1.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_GramSumOfMinors_full_993ad6432229
import Theorems.hex_10.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_LineQuotientDeterminant_full_dc07cd4431ee
import Theorems.hex_0e.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_MixedCoefficient_full_bcf9810a81f3
import Theorems.hex_3f.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_OmitStepPolynomial_full_d194cdedefe9
import Theorems.hex_df.hex_62.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_PluckerFrameChange_full_2da216326664
import Theorems.hex_69.hex_95.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_PolarisationDegreeD_full_4b357514c592
import Theorems.hex_78.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SectionLocalEquation_full_8f5f000c3516
import Theorems.hex_de.hex_62.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SectionNormLog_full_992d9d7f3044
import Theorems.hex_62.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_full_76573683ca89
import Theorems.hex_2d.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_TopPowerDiagonal_full_471185265c2a
import Theorems.hex_02.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_TorusInvariantDiagonal_full_b9a9459ac900
import Theorems.hex_d6.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_UnipotentCoordinates_full_d21ffb83c983
import Theorems.hex_60.hex_82.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_UnipotentLeadingMinor_full_dfc31ebdffca
import Theorems.hex_c9.hex_54.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_ZonalBilinearFormula_full_cf6e0817aae1
import Theorems.hex_40.hex_86.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_ZonalHeightReduction_full_d2297f6cecd6
import Theorems.hex_b5.hex_82.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_ZonalKernelPairing_full_433da8a5ba53
import Theorems.hex_da.hex_16.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_ZonalKernel_full_7a89d2f3d79d
import Theorems.hex_5f.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_fibreConstant_eq_3da786047cc1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.FibreLocal
namespace GroundTheory.Heights₂.Heights.Inter.FibreLocal
attribute [local instance] _root_.GroundTheory.Heights₂.Heights.Inter.FibreLocal.isProbabilityMeasure_sphere
theorem _root_.solution : FibreLocal.Statement := by
  refine ⟨fun k a => ?_, fun k B _ _ a => ?_, fun k hk a => ?_, fun k hk B _ _ a => ?_, fun k => ?_⟩
  · have hc : Continuous fun p : S2 × S2 => eval ![inner ℝ a (p.1 : E3), inner ℝ a (p.2 : E3)] (dgPoly k) :=
      continuous_evalPair _ _ _ (continuous_const.inner (continuous_subtype_val.comp continuous_fst))
        (continuous_const.inner (continuous_subtype_val.comp continuous_snd))
    refine (integral_prod _ (integrable_mul _ hc)).symm.trans ?_
    simp_rw [dgPoly_eq]
    rw [kappa_eq, neg_neg]
    exact FlagBundles.FibreIntegralInvariant.full.1 k a
  · rw [fibreMomentPoly_eq, FlagBundles.FibreIntegralInvariant.full.2 k B a, kappa_eq, neg_neg]
  · have hkk : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [hkk, sphere_moment]
    have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
    rw [hc]
    have hk' : (2 * ((k : ℝ) - 1) + 1) ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    field_simp
    ring
  · rw [pushMomentPoly_eq k hk]
    simp [map_neg, map_pow, map_sum, aeval_X]
  · rw [kappa_eq, FlagBundles.fibreConstant_eq]
    ring
end GroundTheory.Heights₂.Heights.Inter.FibreLocal
