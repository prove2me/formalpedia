-- Prove2me | solution 1 for GlobalTheory.T.cm_projective_module_pairing_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:11:16.071745+00:00
-- url     : https://prove2.me/submissions/ea672cb1-6915-4499-9ca4-fb154d6218e7

import Mathlib
import Definitions.hex_72.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmProjectiveModulePairingP
import Definitions.hex_b5.hex_64.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmProjectiveModulePairingPStatement
import Theorems.hex_e7.hex_24.Thm_GlobalTheory_CompanionTheory_TwGenus_two_unimodular_isometric_padic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (bar : 𝓞 E ≃+* 𝓞 E), (∀ a : 𝓞 E, ((bar a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) → Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E) → ∀ (p : ℕ) [Fact p.Prime] (L L' : Type) [AddCommGroup L] [Module (𝓞 E) L] [Module.Finite (𝓞 E) L] [Module.Projective (𝓞 E) L] [AddCommGroup L'] [Module (𝓞 E) L'] [Module.Finite (𝓞 E) L'] [Module.Projective (𝓞 E) L'] (B : LinearMap.BilinForm ℤ L) (B' : LinearMap.BilinForm ℤ L'), Module.finrank (𝓞 E) L = Module.finrank (𝓞 E) L' → (∀ x, B x x = 0) → Function.Bijective B → (∀ (a : 𝓞 E) x y, B (a • x) y = B x (bar a • y)) → (∀ x, B' x x = 0) → Function.Bijective B' → (∀ (a : 𝓞 E) x y, B' (a • x) y = B' x (bar a • y)) → ∃ φ : (ℤ_[p] ⊗[ℤ] L) ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] L'), (∀ (a : 𝓞 E) (x : L), φ (1 ⊗ₜ (a • x)) = LinearMap.baseChange ℤ_[p] (LinearMap.lsmul (𝓞 E) L' a).toAddMonoidHom.toIntLinearMap (φ (1 ⊗ₜ x))) ∧ ∀ u v, B'.baseChange ℤ_[p] (φ u) (φ v) = B.baseChange ℤ_[p] u v := by
  first | exact @GlobalTheory.CompanionTheory.TwGenus.two_unimodular_isometric_padic | exact GlobalTheory.CompanionTheory.TwGenus.two_unimodular_isometric_padic | (intros; apply GlobalTheory.CompanionTheory.TwGenus.two_unimodular_isometric_padic <;> assumption)
end _root_.GlobalTheory.T
