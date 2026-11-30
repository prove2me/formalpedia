-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JacBridge.jac_equiv_jacquetRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:05:36.656148+00:00
-- url     : https://prove2.me/submissions/beb9ed5a-35c3-4635-b68f-892f2c5c98fa

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_57.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleDeterminantTwist
import Theorems.hex_0a.hex_3a.Thm_GlobalTheory_CompanionTheory_JacBridge_invSqrtModular_levi
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_CompanionTheory_JacBridge_twKer_eq_ker
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_18.Thm_GroundTheory_Automorphic_Iwasawa_mem_blockUpper
import Theorems.hex_ec.hex_d2.Thm_GroundTheory_Automorphic_Measures_coe_parabolicCoord_symm_single
import Theorems.hex_7f.hex_c2.Thm_GroundTheory_Automorphic_Measures_modularCharacter_blockUpper
import Theorems.hex_77.hex_b4.Thm_GroundTheory_Automorphic_Measures_mul_single_mul_apply
import Theorems.hex_09.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacBridge
open GlobalTheory.SmGL Matrix
open scoped Kronecker
open GroundTheory.Automorphic.Parabolic (levi jacquetRep JacquetModule sqrtModular invSqrtModular leviIncl unipotentRadical
  jacquetRep_mk mem_unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper mem_blockUpper)
open GroundTheory.Automorphic.Measures (adLie parabolicCoord ParabolicIndex coe_adLie coe_parabolicCoord_symm_single
  mul_single_mul_apply modularCharacter_blockUpper)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β' : Type} [Fintype β'] [LinearOrder β'] {m' : β' → Type} [∀ j, Fintype (m' j)]
  [∀ j, DecidableEq (m' j)] {N : ℕ}
namespace GlobalTheory.CompanionTheory.JacBridge
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {β' : Type} [Fintype β'] [LinearOrder β'] {m' : β' → Type}
    [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)] {N : ℕ} (e' : (Σ j, m' j) ≃ Fin N) (γ : Fin N → ℕ)
    (hγ : ∀ x y, γ x < γ y ↔ blk e' x < blk e' y) (φ' : Levi k m' ≃* levi k N γ)
    (hφ : ∀ g, ((φ' g : levi k N γ) : GL (Fin N) k) = leviEmb k e' g)
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) :
    Nonempty ((jac e' π).Equiv ((jacquetRep k N γ π).comp φ'.toMonoidHom)) := by
  let L : GlobalTheory.PRep.Jacquet π (unipRad k e') ≃ₗ[ℂ] JacquetModule k N γ π :=
    Submodule.quotEquivOfEq _ _ (twKer_eq_ker hγ π)
  have hL : ∀ v : V, L (Submodule.Quotient.mk v) =
      Representation.Coinvariants.mk (π.comp (unipotentRadical k N γ).subtype) v := fun v => rfl
  have hI : ∀ (g : Levi k m') (x : GlobalTheory.PRep.Jacquet π (unipRad k e')),
      L (jac e' π g x) = ((jacquetRep k N γ π).comp φ'.toMonoidHom) g (L x) := by
    intro g x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (GlobalTheory.PRep.twKer π (unipRad k e') 1) x
    have hp : ((leviIncl (φ' g) : blockUpper k N γ) : GL (Fin N) k) = leviEmb k e' g := hφ g
    have h1 : jac e' π g (Submodule.Quotient.mk v) =
        (((deltaHalf k m' g)⁻¹ : ℂˣ) : ℂ) •
          (Submodule.Quotient.mk (π (leviEmb k e' g) v) : GlobalTheory.PRep.Jacquet π (unipRad k e')) := rfl
    rw [h1, map_smul, hL, hL, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, jacquetRep_mk,
      invSqrtModular_levi hγ g _ hp, hφ g]
  exact ⟨Representation.Equiv.mk' ⟨L.toLinearMap, fun g => LinearMap.ext fun x => hI g x⟩
    L.symm L.left_inv L.right_inv⟩
end GlobalTheory.CompanionTheory.JacBridge
