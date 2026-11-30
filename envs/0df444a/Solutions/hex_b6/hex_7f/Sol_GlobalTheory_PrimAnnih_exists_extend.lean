-- Prove2me | solution 1 for GlobalTheory.PrimAnnih.exists_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:23:49.581213+00:00
-- url     : https://prove2.me/submissions/bee3db89-f1ae-49d3-b59d-b0d4515c1473

import Mathlib
import Definitions.hex_16.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveAnnihilator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open GlobalTheory GlobalTheory.PrimAnnih
namespace GlobalTheory.PrimAnnih
theorem _root_.solution (F Ω : Type) [Field F] [NumberField F] [Field Ω] [CharZero Ω]
    (σ : 𝓞 F →+* Ω) : ∃ σ' : F →ₐ[ℚ] Ω, ∀ a : 𝓞 F, σ' (algebraMap (𝓞 F) F a) = σ a := by
  have hk : RingHom.ker σ = ⊥ := by
    apply Ideal.eq_bot_of_comap_eq_bot (R := ℤ)
    rw [RingHom.comap_ker, show σ.comp (algebraMap ℤ (𝓞 F)) = Int.castRingHom Ω from
      RingHom.ext_int _ _]
    exact (RingHom.injective_iff_ker_eq_bot _).1 Int.cast_injective
  have hinj : Function.Injective σ := (RingHom.injective_iff_ker_eq_bot σ).2 hk
  exact ⟨(IsFractionRing.lift hinj : F →+* Ω).toRatAlgHom,
    fun a => IsFractionRing.lift_algebraMap hinj a⟩
end GlobalTheory.PrimAnnih
