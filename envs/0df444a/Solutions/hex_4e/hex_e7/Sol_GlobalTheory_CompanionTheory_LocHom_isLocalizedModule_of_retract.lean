-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocHom.isLocalizedModule_of_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:09:25.603726+00:00
-- url     : https://prove2.me/submissions/7891bc09-3c97-4f10-8092-7f6e64183d0a

import Mathlib
import Definitions.hex_4e.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHom
variable {R : Type*} [CommRing R]
namespace GlobalTheory.CompanionTheory.LocHom
theorem _root_.solution {M M' N N' : Type*} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup N] [AddCommGroup N'] [Module R M] [Module R M'] [Module R N] [Module R N']
    (S : Submonoid R) (g : M →ₗ[R] M') (h : N →ₗ[R] N') [IsLocalizedModule S h]
    (i : M →ₗ[R] N) (j : N →ₗ[R] M) (i' : M' →ₗ[R] N') (j' : N' →ₗ[R] M')
    (hji : ∀ x, j (i x) = x) (hji' : ∀ x, j' (i' x) = x)
    (hi : ∀ x, h (i x) = i' (g x)) (hj : ∀ y, g (j y) = j' (h y)) :
    IsLocalizedModule S g := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rw [Module.End.isUnit_iff]
    have hu := IsLocalizedModule.map_units h s
    rw [Module.End.isUnit_iff] at hu
    constructor
    · intro x y hxy
      apply (show Function.Injective i' from fun a b e => by rw [← hji' a, ← hji' b, e])
      apply hu.1
      simp only [Module.algebraMap_end_apply] at hxy ⊢
      rw [← map_smul, ← map_smul, hxy]
    · intro y
      obtain ⟨z, hz⟩ := hu.2 (i' y)
      refine ⟨j' z, ?_⟩
      simp only [Module.algebraMap_end_apply] at hz ⊢
      rw [← map_smul, hz, hji']
  · intro y
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalizedModule.surj S h (i' y)
    refine ⟨⟨j x, s⟩, ?_⟩
    simp only at hx ⊢
    rw [hj, ← hx, Submonoid.smul_def, Submonoid.smul_def, map_smul, hji']
  · intro x₁ x₂ e
    have h0 : h (i x₁) = h (i x₂) := by rw [hi, hi, e]
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := S) h0
    refine ⟨c, ?_⟩
    have h1 := congrArg j hc
    simpa only [Submonoid.smul_def, map_smul, hji] using h1
end GlobalTheory.CompanionTheory.LocHom
