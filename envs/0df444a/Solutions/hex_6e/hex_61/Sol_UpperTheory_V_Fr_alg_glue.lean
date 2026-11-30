-- Prove2me | solution 1 for UpperTheory.V.Fr.alg_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:56:00.205887+00:00
-- url     : https://prove2.me/submissions/1225d351-8856-4d3e-8158-296629cb0dcd

import Definitions.hex_f7.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgDefs
import Definitions.hex_4f.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgGlue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution :
    ∀ {O A D : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing D] [Algebra O D] (𝔪 : Ideal D), ⨅ N : ℕ, 𝔪 ^ N = ⊥ → ∀ f : ∀ N : ℕ, A →ₐ[O] D ⧸ 𝔪 ^ (N + 1), (∀ a, ∃ d, ∀ N, Ideal.Quotient.mk (𝔪 ^ (N + 1)) d = f N a) → ∃ ξ : A →ₐ[O] D, ∀ a N, Ideal.Quotient.mk (𝔪 ^ (N + 1)) (ξ a) = f N a := by
  intro O A D _ _ _ _ _ 𝔪 hm f hf
  choose g hg using hf
  have uniq : ∀ x y : D, (∀ N : ℕ, Ideal.Quotient.mk (𝔪 ^ (N + 1)) x
      = Ideal.Quotient.mk (𝔪 ^ (N + 1)) y) → x = y := by
    intro x y h
    have hxy : x - y ∈ (⨅ N : ℕ, 𝔪 ^ N) := by
      rw [Ideal.mem_iInf]
      intro N
      exact Ideal.pow_le_pow_right (Nat.le_succ N) (Ideal.Quotient.eq.1 (h N))
    rw [hm, Ideal.mem_bot] at hxy
    exact sub_eq_zero.1 hxy
  refine ⟨{ toFun := g
            map_one' := uniq _ _ fun N => by rw [hg, map_one, map_one]
            map_mul' := fun a b => uniq _ _ fun N => by rw [hg, map_mul, map_mul, hg, hg]
            map_zero' := uniq _ _ fun N => by rw [hg, map_zero, map_zero]
            map_add' := fun a b => uniq _ _ fun N => by rw [hg, map_add, map_add, hg, hg]
            commutes' := fun r => uniq _ _ fun N => by
              rw [hg, AlgHom.commutes]; rfl }, fun a N => hg a N⟩
end UpperTheory.V.Fr
