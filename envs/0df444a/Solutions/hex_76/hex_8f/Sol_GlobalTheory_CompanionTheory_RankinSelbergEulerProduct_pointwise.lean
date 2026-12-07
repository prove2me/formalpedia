-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:33.740412+00:00
-- url     : https://prove2.me/submissions/12cf65d4-68d8-418a-930a-5a1919d31738

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
import Theorems.hex_a5.hex_53.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_realPart_mul
import Theorems.hex_8c.hex_0d.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_realPart_eq_of_infAt
import Theorems.hex_ea.hex_5b.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_realPart_diag
import Theorems.hex_51.hex_a6.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_toIdele_symm
import Theorems.hex_83.hex_f6.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_modPow_symm
import Theorems.hex_1e.hex_85.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_local_prod
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
theorem _root_.solution (hB : B0) (hM : M0) (hm : Mod N ω W μ₁ μ₂ φ₀)
    (hE : ∀ g : G2, W g = W (realEmb (realPart g)) *
      ∏ᶠ v : Pl, W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) (finAt v g)) {S : Finset Pl}
    (hS : ∀ v, pOf v ∣ N → v ∈ S) (c : HeckeCharacter ℚ) {x : ∀ v : S, Qv v.1} {h : G2} (hxh : IsUn S x h)
    (s : ℂ) {κ : G2} (hκ : ∀ v, finAt v κ ∈ integralGL (Qv v) 2) (a : (InfiniteAdeleRing ℚ)ˣ) (b : Afˣ) :
    W (dg2 ((IdeleGroup.prodEquiv ℚ).symm (a, b)) 1 * κ) * conj (W (dg2 ((IdeleGroup.prodEquiv ℚ).symm (a, b)) 1 * κ * h)) *
        (c.toIdele ((IdeleGroup.prodEquiv ℚ).symm (a, b)) : ℂ) * modPow ((IdeleGroup.prodEquiv ℚ).symm (a, b)) (s - 1) =
      ((fun y => W (realEmb y) * conj (W (realEmb y)))
          (realPart (dg2 ((IdeleGroup.prodEquiv ℚ).symm (a, 1)) 1 * κ)) *
        (GodementSection.infChar c a : ℂ) * ((GodementSection.infMod a : ℝ) : ℂ) ^ (s - 1)) *
      ((∏ v : S, Aloc μ₁ μ₂ φ₀ c s S x κ v (lf v.1 b)) * ∏ᶠ v : {v : Pl // v ∉ S}, Gloc μ₁ μ₂ c s v.1 (lf v.1 b)) := by
  obtain ⟨g, hg⟩ : ∃ g, g = dg2 ((IdeleGroup.prodEquiv ℚ).symm (a, b)) 1 * κ := ⟨_, rfl⟩
  have hr : realPart (g * h) = realPart g := by
    rw [realPart_mul, realPart_eq_of_infAt hxh.2.2, mul_one]
  have hr' : realPart (dg2 ((IdeleGroup.prodEquiv ℚ).symm (a, 1)) 1 * κ) = realPart g := by
    rw [hg, realPart_mul, realPart_mul, realPart_diag a b 1]
  rw [← local_prod hB hM hm hS c hxh s hκ a b hg, ← hg, hr', hE g, hE (g * h), hr, toIdele_symm, modPow_symm, map_mul]
  ring
end GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
