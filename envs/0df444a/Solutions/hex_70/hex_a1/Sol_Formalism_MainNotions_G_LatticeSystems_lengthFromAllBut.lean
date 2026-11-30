-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.lengthFromAllBut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:43:19.548581+00:00
-- url     : https://prove2.me/submissions/54f5ec7b-07a9-47eb-a50c-f918eb6574a9

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_4f.hex_4e.Thm_Formalism_MainNotions_G_LatticeSystems_ln_length_pow
import Theorems.hex_8b.hex_d6.Thm_Formalism_MainNotions_G_LatticeSystems_ln_conv
import Theorems.hex_3d.hex_54.Thm_Formalism_G0_CyclicSpanLengthLemmas_lengthPart2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.G0
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {R X : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup X] [Module R X] (a : R) (ha : a ≠ 0) (M N : Submodule R X)
    [Module.Free R M] [Module.Finite R M] (d : ℕ) (hd : Module.finrank R M = d)
    (τ S V : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (h1 : ∀ β < V, ∃ C : Finset X, (↑C : Set X) ⊆ M ∧ (C.card : ℝ) ≤ d * s ^ (β + 1) ∧
      ∀ x ∈ M, a ^ (τ + β * S) • x ∈ N ⊔ Submodule.span R (↑C : Set X))
    (h2 : Formalism.G0.AllButLE a M N 0 (V * S)) :
    ∃ ℓ : ℕ, Module.length R (↥M ⧸ Submodule.comap M.subtype (N ⊓ (Ideal.span {a ^ τ}) • M)) = ℓ ∧
      (ℓ : ℝ) ≤ ((Module.length R (R ⧸ Ideal.span {a})).toNat : ℝ) * ((d : ℝ) * τ + 2 * S * s * d) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨e, u, hau⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hlen : Module.length R (R ⧸ Ideal.span {a}) = e := by
    rw [hau, Ideal.span_singleton_mul_left_unit u.isUnit]
    exact ln_length_pow ϖ hϖ e
  have hspan : Ideal.span {a ^ τ} = Ideal.span {ϖ ^ (e * τ)} := by
    rw [hau, mul_pow, ← pow_mul, ← Units.val_pow_eq_pow_val,
      Ideal.span_singleton_mul_left_unit (u ^ τ).isUnit]
  obtain ⟨ℓ, hℓ, hb⟩ := CyclicSpanLengthLemmas.lengthPart2 ϖ hϖ M N d hd (e * τ) (e * S) V s hs0 hs
    (by
      intro β hβ
      obtain ⟨C, hC, hcard, hx⟩ := h1 β hβ
      refine ⟨C, hC, hcard, fun x hxM => ?_⟩
      have := ln_conv u ϖ a e hau (τ + β * S) x _ (hx x hxM)
      have he : e * τ + β * (e * S) = e * (τ + β * S) := by ring
      rw [he]
      exact this)
    (by
      obtain ⟨C, hC, hcard, hx⟩ := h2
      refine ⟨C, hC, hcard, fun x hxM => ?_⟩
      have := ln_conv u ϖ a e hau (V * S) x _ (hx x hxM)
      have he : V * (e * S) = e * (V * S) := by ring
      rw [he]
      exact this)
  refine ⟨ℓ, by rw [hspan]; exact hℓ, ?_⟩
  rw [hlen, ENat.toNat_natCast]
  refine hb.trans (le_of_eq ?_)
  push_cast
  ring
end Formalism.MainNotions.G.LatticeSystems
