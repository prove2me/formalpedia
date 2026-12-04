-- Prove2me | solution 1 for GlobalTheory.DownLift.SplitRel.rel_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:08:42.101617+00:00
-- url     : https://prove2.me/submissions/532e881b-07cf-4015-9a8f-d0801b10498f

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceInvariantFormsSeparateThetaFunctionsStatement
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_10.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaShapeRelationDropSplitPlace
import Theorems.hex_31.hex_11.Thm_GlobalTheory_DownLift_SplitRel_half_conj
import Theorems.hex_3a.hex_fd.Thm_GlobalTheory_DownLift_SplitRel_half_add
import Theorems.hex_b3.hex_32.Thm_GlobalTheory_DownLift_SplitRel_shape_off
import Theorems.hex_64.hex_cc.Thm_GlobalTheory_DownLift_SplitRel_heisO_factor
import Theorems.hex_4d.hex_85.Thm_GlobalTheory_DownLift_SplitRel_form_sum
import Theorems.hex_30.hex_49.Thm_GlobalTheory_DownLift_SplitRel_sum_map_single
import Theorems.hex_83.hex_92.Thm_GlobalTheory_DownLift_SplitRel_mem_support_sum_single
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_94.hex_9c.Thm_GlobalTheory_DownLift_GenFinite_theta_smul
import Theorems.hex_88.hex_ec.Thm_GlobalTheory_DownLift_GenFinite_theta_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_SplitScalar_form_sum
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_bc.hex_c9.Thm_GlobalTheory_T_splitPlace_invariantForms_separate_thetaFunctions
import Theorems.hex_65.hex_28.Thm_GlobalTheory_ThetaClosed_isThetaFunO_heisO_all
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitRel
open GlobalTheory.SplitScalar
variable {D : D7}
namespace GlobalTheory.DownLift.SplitRel
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S T : HSp D} {a E : AE D}
    (ha : IsSplitIdem D a) (hE : a + cA D a = E) {Φ g₁ g₂ : WO S T → ℂ}
    (ht₁ : IsThetaFunO ψ S T g₁) (ht₂ : IsThetaFunO ψ S T g₂)
    (hs₁ : HasShape ψ S T a Φ g₁) (hs₂ : HasShape ψ S T a Φ g₂) (Q Q' : WO S T → Prop)
    (hQ : ∀ u, Q' u → Q ((1 - E) • u))
    (hrel : ∀ c : WO S T →₀ ℂ, (∀ u ∈ c.support, Q u) → (c.sum fun u z => z • heisO ψ S T u g₁) = 0 →
      (c.sum fun u z => z • heisO ψ S T u g₂) = 0)
    (c : WO S T →₀ ℂ) (hc : ∀ u ∈ c.support, Q' u) (h1 : (c.sum fun u z => z • heisO ψ S T u g₁) = 0) :
    (c.sum fun u z => z • heisO ψ S T u g₂) = 0 := by
  have hsep := GlobalTheory.T.splitPlace_invariantForms_separate_thetaFunctions D ψ S T hψ a ha
  have hz : ∀ x, heisO ψ S T x (0 : WO S T → ℂ) = 0 := fun x => (heisL ψ S T x).map_zero
  have hlc : ∀ (k : WO S T → ℂ) (τ : WO S T → WO S T) (g : WO S T → ℂ), IsThetaFunO ψ S T g →
      IsThetaFunO ψ S T (c.sum fun u z => (z * k u) • heisO ψ S T (τ u) g) := fun k τ g hg =>
    theta_sum c.support _ g hg fun u _ => theta_smul _ (GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hψ hg _)
  have hlc0 : ∀ g, IsThetaFunO ψ S T g → IsThetaFunO ψ S T (c.sum fun u z => z • heisO ψ S T u g) := fun g hg =>
    theta_sum c.support _ g hg fun u _ => theta_smul _ (GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hψ hg _)
  by_cases hΦ : ∀ x, IsHalf a x → Φ x = 0
  · have hg2 : g₂ = 0 := hsep g₂ ht₂ fun ℓ hℓ x hx => by
      obtain ⟨k, hk⟩ := hs₂ ℓ hℓ
      rw [hk x hx, hΦ x hx, mul_zero]
    subst hg2
    unfold Finsupp.sum
    refine Finset.sum_eq_zero fun u _ => ?_
    show c u • heisO ψ S T u 0 = 0
    rw [hz, smul_zero]
  push_neg at hΦ
  obtain ⟨x₀, hx₀, h0⟩ := hΦ
  choose p hp using fun x u => heisO_factor ψ S T hE x u
  have key : ∀ g, IsThetaFunO ψ S T g → HasShape ψ S T a Φ g → ∀ ℓ, InvForm ψ S T a ℓ → ∀ x, IsHalf a x →
      ℓ (heisO ψ S T x (c.sum fun u z => z • heisO ψ S T u g)) =
        ℓ (heisO ψ S T x₀ (c.sum fun u z => (z * (p x u * Φ (x + a • u) * (Φ x₀)⁻¹)) •
          heisO ψ S T ((1 - E) • u) g)) := by
    intro g hg hsg ℓ hℓ x hx
    rw [form_sum, form_sum]
    refine Finsupp.sum_congr fun u _ => ?_
    have ht : IsThetaFunO ψ S T (heisO ψ S T (x + a • u) (heisO ψ S T ((1 - E) • u) g)) :=
      GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hψ (GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hψ hg _) _
    rw [heisO_smul, heisO_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hp x u g, map_smul,
      smul_eq_mul, hℓ _ (half_conj ha u) _ ht, shape_off hψ ha hE hsg hx₀ h0 hℓ u (half_add ha hx u)]
    ring
  have shp : ∀ g, HasShape ψ S T a Φ g → ∀ ℓ, InvForm ψ S T a ℓ → ∀ (k : WO S T → ℂ) y, IsHalf a y →
      ℓ (heisO ψ S T y (c.sum fun u z => (z * k u) • heisO ψ S T ((1 - E) • u) g)) =
        Φ y * (Φ x₀)⁻¹ * ℓ (heisO ψ S T x₀ (c.sum fun u z => (z * k u) • heisO ψ S T ((1 - E) • u) g)) := by
    intro g hsg ℓ hℓ k y hy
    rw [form_sum, form_sum, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [heisO_smul, heisO_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      shape_off hψ ha hE hsg hx₀ h0 hℓ u hy]
    ring
  have hA : ∀ x, IsHalf a x → (c.sum fun u z => (z * (p x u * Φ (x + a • u) * (Φ x₀)⁻¹)) •
      heisO ψ S T ((1 - E) • u) g₁) = 0 := by
    intro x hx
    refine hsep _ (hlc _ _ g₁ ht₁) fun ℓ hℓ y hy => ?_
    rw [shp g₁ hs₁ ℓ hℓ _ y hy, ← key g₁ ht₁ hs₁ ℓ hℓ x hx, h1, hz, map_zero, mul_zero]
  have hB : ∀ x, IsHalf a x → (c.sum fun u z => (z * (p x u * Φ (x + a • u) * (Φ x₀)⁻¹)) •
      heisO ψ S T ((1 - E) • u) g₂) = 0 := by
    intro x hx
    have h := hrel (c.sum fun u z => Finsupp.single ((1 - E) • u) (z * (p x u * Φ (x + a • u) * (Φ x₀)⁻¹)))
      (fun u hu => by
        obtain ⟨u₀, h₀, rfl⟩ := mem_support_sum_single c _ (fun u => (1 - E) • u) hu
        exact hQ u₀ (hc u₀ h₀))
      (by rw [sum_map_single]; exact hA x hx)
    rwa [sum_map_single] at h
  exact hsep _ (hlc0 g₂ ht₂) fun ℓ hℓ x hx => by rw [key g₂ ht₂ hs₂ ℓ hℓ x hx, hB x hx, hz, map_zero]
end GlobalTheory.DownLift.SplitRel
