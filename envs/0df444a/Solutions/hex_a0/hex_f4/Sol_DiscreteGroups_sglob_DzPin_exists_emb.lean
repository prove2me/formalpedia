-- Prove2me | solution 1 for DiscreteGroups.sglob.DzPin.exists_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:32:19.797074+00:00
-- url     : https://prove2.me/submissions/eb7e0ef4-4ef8-4d9b-ab44-f312fcffb18f

import Mathlib
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA
import Definitions.hex_ac.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickTeich
import Definitions.hex_a6.hex_78.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin
namespace DiscreteGroups.sglob.DzPin
theorem _root_.solution (m : ℕ) [NeZero m] (L : Type) [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {m} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ m) (c : ℂ)
    (hc : IsPrimitiveRoot c m) : ∃ φ : L →+* ℂ, φ ζ = c := by
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)
  let x : primitiveRoots m ℂ := ⟨c, (mem_primitiveRoots (NeZero.pos m)).2 hc⟩
  refine ⟨((hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm x).toRingHom, ?_⟩
  have h := congrArg Subtype.val ((hζ.embeddingsEquivPrimitiveRoots ℂ hirr).apply_symm_apply x)
  rw [IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe] at h
  exact h
end DiscreteGroups.sglob.DzPin
