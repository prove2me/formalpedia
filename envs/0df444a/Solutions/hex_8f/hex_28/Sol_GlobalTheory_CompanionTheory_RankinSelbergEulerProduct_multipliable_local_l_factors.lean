-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.multipliable_local_l_factors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:08.763459+00:00
-- url     : https://prove2.me/submissions/c60e0dbd-8f7d-465e-adda-ce6a1c38500b

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
import Theorems.hex_3c.hex_e2.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_isUnit1_mul
import Theorems.hex_05.hex_91.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_isUnit1_inv
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
variable {N : ℕ} {ω : HeckeCharacter ℚ} {W : G2 → ℂ} {μ₁ μ₂ : ∀ v : Pl, (Qv v)ˣ →* ℂˣ}
  {φ₀ : ∀ v : Pl, (Fin 2 → Qv v) → ℂ}
namespace GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
theorem _root_.solution (hB : B0) (hE2 : E2) (hm : Mod N ω W μ₁ μ₂ φ₀) (S : Finset Pl)
    (c : HeckeCharacter ℚ) {s : ℂ} (hs : 1 < s.re) :
    Multipliable fun v : {v : Pl // v ∉ S} => lf3 (μ₁ v.1 * (μ₂ v.1)⁻¹) (localChar c v.1) s := by
  have hc : ∀ v, IsUnit1 (localChar c v) := fun v => (hB.1 v).2.2.2.2.2.2 c
  have hν : ∀ v, IsUnit1 (μ₁ v * (μ₂ v)⁻¹) := fun v => isUnit1_mul (hm.u₁ v) (isUnit1_inv (hm.u₂ v))
  have m1 := (hE2 S s hs).2 (fun v => (μ₁ v * (μ₂ v)⁻¹) * localChar c v) fun v => isUnit1_mul (hν v) (hc v)
  have m2 := (hE2 S s hs).2 (fun v => localChar c v) hc
  have m3 := (hE2 S s hs).2 (fun v => (μ₁ v * (μ₂ v)⁻¹)⁻¹ * localChar c v)
    fun v => isUnit1_mul (isUnit1_inv (hν v)) (hc v)
  exact (m1.mul m2).mul m3
end GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
