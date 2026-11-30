-- Prove2me | solution 1 for UpperTheory.V.Stick.red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:55:01.986562+00:00
-- url     : https://prove2.me/submissions/4c046cd5-d32a-4498-8b34-354662c49c2c

import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_4a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_ImportsBis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open scoped nonZeroDivisors
namespace UpperTheory.V.Stick
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 K)),
    (Ideal.absNorm P = p → ∃ π : 𝓞 K →+* ZMod p, RingHom.ker π = P) ∧
    ∀ π : 𝓞 K →+* ZMod p, RingHom.ker π = P → Ideal.absNorm P = p ∧ P.IsMaximal ∧ Prime P ∧ (p : 𝓞 K) ∈ P := by
  intro K _ _ p hp P
  have hpp : p.Prime := hp.out
  have hcard : ∀ π : 𝓞 K →+* ZMod p, Function.Surjective π := fun π x => by
    refine ⟨(x.val : 𝓞 K), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun h => ?_, fun π hπ => ?_⟩
  · have hfin : Finite (𝓞 K ⧸ P) := by
      rw [← Ideal.absNorm_ne_zero_iff, h]
      exact hpp.ne_zero
    let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
    have hc : Fintype.card (𝓞 K ⧸ P) = p := by
      rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, h]
    let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hpp hc
    refine ⟨(e.symm : (𝓞 K ⧸ P) →+* ZMod p).comp (Ideal.Quotient.mk P), ?_⟩
    rw [RingHom.ker_comp_of_injective _ e.symm.injective, Ideal.mk_ker]
  · have hs := hcard π
    have e : (𝓞 K ⧸ P) ≃+* ZMod p := hπ ▸ RingHom.quotientKerEquivOfSurjective hs
    have hn : Ideal.absNorm P = p := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr e.toEquiv, Nat.card_zmod]
    have hmax : P.IsMaximal := hπ ▸ RingHom.ker_isMaximal_of_surjective π hs
    refine ⟨hn, hmax, ?_, ?_⟩
    · refine Ideal.prime_of_isPrime ?_ hmax.isPrime
      rintro rfl
      rw [Ideal.absNorm_bot] at hn
      exact hpp.ne_zero hn.symm
    · rw [← hπ, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
end UpperTheory.V.Stick
