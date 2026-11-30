-- Prove2me | solution 1 for UpperTheory.WildB.casimir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:36:59.376069+00:00
-- url     : https://prove2.me/submissions/57ea6f02-abfc-46b3-b1fd-c37e9eb9f5bf

import Mathlib
import Definitions.hex_d0.hex_30.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_TraceForm
import Definitions.hex_2c.hex_88.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_DualFamily
import Definitions.hex_e5.hex_d1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_EmbSum
import Definitions.hex_26.hex_e3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_Casimir
import Theorems.hex_be.hex_34.Thm_UpperTheory_WildB_dualFamily
import Theorems.hex_45.hex_ef.Thm_UpperTheory_WildB_embSum
import Theorems.hex_66.hex_b6.Thm_UpperTheory_WildB_traceForm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct NNReal
open Classical
namespace UpperTheory.WildB
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] (d : 𝓞 E) (m : ℕ), d ∈ differentIdeal ℤ (𝓞 E) → d ≠ 0 → (∀ a ∈ differentIdeal ℤ (𝓞 E), d ∣ (m : 𝓞 E) * a) → ∃ (n : ℕ) (a b : Fin n → 𝓞 E) (lam : 𝓞 E →+ ℤ), (∀ x : 𝓞 E, ∑ j, lam (b j * x) • a j = (m : 𝓞 E) * x) ∧ (∀ x : 𝓞 E, ∃ M : Fin n → Fin n → ℤ, (∀ j, x * a j = ∑ i, M i j • a i) ∧ ∀ i, x * b i = ∑ j, M i j • b j) ∧ ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (φ ψ : E →+* C), ∑ j, φ (a j : E) * ψ (b j : E) = if ψ = φ then φ (d : E) else 0 := by
  intro E _ _ d m hd hd0 hm
  obtain ⟨lam, hlam⟩ := UpperTheory.WildB.traceForm E d m hd0 hm
  obtain ⟨n, a, b, h1, h2, h3⟩ := UpperTheory.WildB.dualFamily E d hd hd0
  have hs : ∀ (z : Fin n → ℤ) (c : Fin n → 𝓞 E),
      algebraMap (𝓞 E) E (∑ j, z j • c j) = ∑ j, (z j : ℚ) • (c j : E) := by
    intro z c
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  refine ⟨n, a, b, lam, fun x => ?_, fun x => ?_,
    fun C _ _ _ φ ψ => UpperTheory.WildB.embSum E d hd0 n a b h1 C φ ψ⟩
  · apply RingOfIntegers.coe_injective
    rw [hs, map_mul, map_natCast, ← h1 ((m : E) * algebraMap (𝓞 E) E x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hlam]
    congr 2
    change (m : E) * ((b j : E) * (x : E)) / (d : E) = (m : E) * (x : E) * (b j : E) / (d : E)
    ring
  · choose M hM using h3 x
    refine ⟨M, fun j => ?_, fun i => ?_⟩
    · apply RingOfIntegers.coe_injective
      rw [hs (fun i => M i j), map_mul, ← h1 (algebraMap (𝓞 E) E x * algebraMap (𝓞 E) E (a j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hM]
    · apply RingOfIntegers.coe_injective
      rw [hs (fun j => M i j), map_mul, ← h2 (algebraMap (𝓞 E) E x * algebraMap (𝓞 E) E (b i))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hM, mul_right_comm]
end UpperTheory.WildB
