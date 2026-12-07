-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerGL2Bound.rad_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:26.32418+00:00
-- url     : https://prove2.me/submissions/46be5fed-1691-49b9-9c41-c768e51313c1

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_df.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLe
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_5b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPow
import Definitions.hex_bf.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl2ComplexIwasawaDecomposition
import Definitions.hex_38.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteBoundComplex
import Definitions.hex_d3.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL2BoundComplex
import Theorems.hex_b8.hex_90.Thm_GlobalTheory_CompanionTheory_WhittakerGL2Bound_log_one_add_inv_le
import Theorems.hex_07.hex_4c.Thm_GlobalTheory_CompanionTheory_WhittakerGL2Bound_rad_le_left
import Theorems.hex_9b.hex_8d.Thm_GlobalTheory_CompanionTheory_WhittakerGL2Bound_rad_le_right
import Theorems.hex_e5.hex_2a.Thm_GlobalTheory_CompanionTheory_WhittakerGL2Bound_integral_left
import Theorems.hex_e6.hex_6d.Thm_GlobalTheory_CompanionTheory_WhittakerGL2Bound_rad_integrableOn
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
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
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerGL2Bound
namespace GlobalTheory.CompanionTheory.WhittakerGL2Bound
theorem _root_.solution (s : ℝ) (hs : 0 < s) :
    ∫ r in Set.Ioi (0 : ℝ), rad s r ≤ 1 + |Real.log (s ^ 2)| := by
  have ha : 0 < s⁻¹ := inv_pos.2 hs
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 s⁻¹ ∪ Set.Ioi s⁻¹ :=
    (Set.Ioc_union_Ioi_eq_Ioi ha.le).symm
  have hi := rad_integrableOn s hs
  have hi1 : IntegrableOn (rad s) (Set.Ioc 0 s⁻¹) := hi.mono_set (by
    intro r hr; exact hr.1)
  have hi2 : IntegrableOn (rad s) (Set.Ioi s⁻¹) := hi.mono_set (by
    intro r hr; exact ha.trans hr)
  have hu : ∫ r in Set.Ioi (0 : ℝ), rad s r =
      (∫ r in Set.Ioc 0 s⁻¹, rad s r) + ∫ r in Set.Ioi s⁻¹, rad s r := by
    rw [hsplit]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi1 hi2
  have hl : IntegrableOn (fun r : ℝ => r * (1 + r ^ 2)⁻¹) (Set.Ioc 0 s⁻¹) :=
    (continuous_id.mul (Continuous.inv₀ (by fun_prop) fun r => by positivity)).integrableOn_Ioc
  have h1 : ∫ r in Set.Ioc 0 s⁻¹, rad s r ≤ Real.log (1 + (s⁻¹) ^ 2) / 2 := by
    rw [← integral_left _ ha]
    exact setIntegral_mono_on hi1 hl measurableSet_Ioc fun r hr => rad_le_left s hr.1
  have hb : IntegrableOn (fun r : ℝ => (s ^ 2)⁻¹ * r ^ (-3 : ℝ)) (Set.Ioi s⁻¹) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).const_mul _
  have h2 : ∫ r in Set.Ioi s⁻¹, rad s r ≤ 1 / 2 := by
    have e : ∫ r in Set.Ioi s⁻¹, (s ^ 2)⁻¹ * r ^ (-3 : ℝ) = 1 / 2 := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha]
      have e2 : (s⁻¹) ^ ((-3 : ℝ) + 1) = s ^ 2 := by
        rw [show ((-3 : ℝ) + 1) = -2 by norm_num, Real.rpow_neg ha.le, Real.inv_rpow hs.le,
          inv_inv]
        norm_cast
      rw [e2]
      field_simp
      norm_num
    rw [← e]
    exact setIntegral_mono_on hi2 hb measurableSet_Ioi fun r hr =>
      rad_le_right hs (ha.trans hr)
  have h3 := log_one_add_inv_le (s ^ 2) (by positivity)
  have h4 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have e3 : (s⁻¹) ^ 2 = (s ^ 2)⁻¹ := by rw [inv_pow]
  rw [hu]
  rw [e3] at h1
  linarith [abs_nonneg (Real.log (s ^ 2))]
end GlobalTheory.CompanionTheory.WhittakerGL2Bound
