-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.integral_mul_rightMul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:21:04.926133+00:00
-- url     : https://prove2.me/submissions/c24da302-8374-47b6-89ef-9ab0227ba37b

import Mathlib
import Definitions.hex_67.hex_a7.Def_GroundTheory_AutomorphicForms_QuotientRightRegular
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Theorems.hex_76.hex_99.Thm_GroundTheory_Automorphic_RightCosetSpace_finite_support_automorphicKernel
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_94.hex_7b.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_mul_eq_integral_mul_automorphize
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply


attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk

set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [DiscreteTopology Γ]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
omit [μ.IsMulRightInvariant]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ)
    (φ : C(RightCosetSpace Γ, ℂ)) (x : RightCosetSpace Γ) :
    ∫ g, f g * φ (rightMul Γ g x) ∂μ =
      ∫ y, quotientKernel Γ f (x, y) * φ y ∂quotientMeasure Γ μ := by
  obtain ⟨a, rfl⟩ := mk_surjective Γ x
  have h1 : ∫ g, f g * φ (rightMul Γ g (mk Γ a)) ∂μ = ∫ g, φ (mk Γ g) * f (a⁻¹ * g) ∂μ := by
    rw [← integral_mul_left_eq_self (fun g => φ (mk Γ g) * f (a⁻¹ * g)) a]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [rightMul_mk, inv_mul_cancel_left, mul_comm]
  have hcs : HasCompactSupport fun g => f (a⁻¹ * g) :=
    f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft a⁻¹)
  have hint : Integrable (fun g => φ (mk Γ g) * f (a⁻¹ * g)) μ :=
    ((φ.continuous.comp (continuous_mk Γ)).mul
      (f.continuous.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      hcs.mul_left
  rw [h1, integral_mul_eq_integral_mul_automorphize μ hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  obtain ⟨b, rfl⟩ := mk_surjective Γ y
  dsimp only
  rw [quotientKernel_mk, mul_comm]
  congr 1
  change ∑' γ : Γ, f (a⁻¹ * (γ • b)) = _
  simp_rw [Subgroup.smul_def, smul_eq_mul, ← mul_assoc]
  exact tsum_eq_finsum (finite_support_automorphicKernel Γ f (a, b))
end GroundTheory.Automorphic.RightCosetSpace
