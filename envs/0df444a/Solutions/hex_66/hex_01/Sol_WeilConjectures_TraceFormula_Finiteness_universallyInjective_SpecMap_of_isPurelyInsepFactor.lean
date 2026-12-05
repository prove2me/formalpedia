-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.universallyInjective_SpecMap_of_isPurelyInsepFactor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:29.18458+00:00
-- url     : https://prove2.me/submissions/d1ca6e71-8156-4392-95a0-f6acd54ebd2d

import Mathlib
import Definitions.hex_1c.hex_ec.Def_WeilConjectures_TraceFormula_FinitenessRadPushAlg

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.universallyInjective_SpecMap_of_isPurelyInsepFactor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false

section Spec

variable {C D : CommRingCat.{u}} {β : C ⟶ D}

/-- Purely inseparable finite maps are universally injective -/
theorem _root_.solution (hβ : IsPurelyInsepFactor β) :
    UniversallyInjective (Spec.map β) := by
  obtain ⟨-, -, q, hq, hq0, hpow⟩ := hβ
  refine ((tfae_universallyInjective (Spec.map β)).out 0 1).2 ?_
  intro K _ a b h
  dsimp only at h
  rw [← Spec.map_preimage a, ← Spec.map_preimage b, ← Spec.map_comp, ← Spec.map_comp] at h
  rw [← Spec.map_preimage a, ← Spec.map_preimage b]
  congr 1
  have h' := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  apply CommRingCat.hom_ext
  ext x
  obtain ⟨n, r, hr⟩ := hpow x
  have hf : (Spec.preimage a).hom.comp β.hom = (Spec.preimage b).hom.comp β.hom := h'
  apply pow_injective_field_of_prime ((Spec.preimage a).hom.comp β.hom) hq hq0 n
  change (Spec.preimage a).hom x ^ _ = (Spec.preimage b).hom x ^ _
  rw [← map_pow, ← map_pow, ← hr]
  exact congrArg (fun φ : C →+* _ ↦ φ r) hf

end Spec

end WeilConjectures.TraceFormula.Finiteness
end

end
