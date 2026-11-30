-- Prove2me | solution 1 for GlobalTheory.KZ.ES.RootGal.apply_eq_sl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:54:54.694357+00:00
-- url     : https://prove2.me/submissions/dee6c86d-350d-4221-858e-91d972808054

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
import Theorems.hex_2b.hex_3f.Thm_GlobalTheory_KZ_ES_RootGal_mem_levF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES.RootGal
theorem _root_.solution (X : Tower Ω ε) (M₀ : ℕ) (E : IntermediateField (levF X M₀) (AlgebraicClosure X.K))
    (τ : E ≃ₐ[levF X M₀] E) (f₀ : X.K) (h₀ : algebraMap X.K (AlgebraicClosure X.K) f₀ ∈ E)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma M₀)
    (hτ : (τ ⟨_, h₀⟩ : AlgebraicClosure X.K) = algebraMap X.K (AlgebraicClosure X.K) (X.sl (ofSL γ) f₀))
    (x : AlgebraicClosure X.K) (hx : x ∈ (levF X M₀)⟮algebraMap X.K (AlgebraicClosure X.K) f₀⟯) :
    ∃ (f : X.K) (h : x ∈ E), algebraMap X.K (AlgebraicClosure X.K) f = x ∧
      (τ ⟨x, h⟩ : AlgebraicClosure X.K) = algebraMap X.K (AlgebraicClosure X.K) (X.sl (ofSL γ) f) := by
  induction hx using adjoin_induction with
  | mem x hx =>
    obtain rfl := hx
    exact ⟨f₀, h₀, rfl, hτ⟩
  | algebraMap c =>
    obtain ⟨f, hf, hc⟩ := (mem_levF X M₀ c).1 c.2
    refine ⟨f, E.algebraMap_mem c, hc, ?_⟩
    rw [hf γ hγ, hc]
    exact congrArg Subtype.val (τ.commutes c)
  | add x y _ _ ihx ihy =>
    obtain ⟨f, hx, rfl, h1⟩ := ihx
    obtain ⟨g, hy, rfl, h2⟩ := ihy
    refine ⟨f + g, E.add_mem hx hy, map_add _ _ _, ?_⟩
    rw [map_add (X.sl _), map_add (algebraMap X.K (AlgebraicClosure X.K)) (X.sl _ f), ← h1, ← h2]
    exact congrArg Subtype.val (map_add τ ⟨_, hx⟩ ⟨_, hy⟩)
  | inv x _ ihx =>
    obtain ⟨f, hx, rfl, h1⟩ := ihx
    refine ⟨f⁻¹, E.inv_mem hx, map_inv₀ _ _, ?_⟩
    rw [map_inv₀ (X.sl _), map_inv₀ (algebraMap X.K (AlgebraicClosure X.K)) (X.sl _ f), ← h1]
    exact congrArg Subtype.val (map_inv₀ τ ⟨_, hx⟩)
  | mul x y _ _ ihx ihy =>
    obtain ⟨f, hx, rfl, h1⟩ := ihx
    obtain ⟨g, hy, rfl, h2⟩ := ihy
    refine ⟨f * g, E.mul_mem hx hy, map_mul _ _ _, ?_⟩
    rw [map_mul (X.sl _), map_mul (algebraMap X.K (AlgebraicClosure X.K)) (X.sl _ f), ← h1, ← h2]
    exact congrArg Subtype.val (map_mul τ ⟨_, hx⟩ ⟨_, hy⟩)
end GlobalTheory.KZ.ES.RootGal
