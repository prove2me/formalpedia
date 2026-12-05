-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isField_atPrime_of_minimal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:20.807617+00:00
-- url     : https://prove2.me/submissions/1950625b-df6e-4e19-961b-0cdad794bdd8

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isField_atPrime_of_minimal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open IntermediateField

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency false

universe u

variable {R : Type u} [CommRing R]

/-- Localization of a reduced ring at a minimal prime is a field -/
theorem _root_.solution [IsReduced R] (p : Ideal R) [p.IsPrime]
    (hp : p ∈ minimalPrimes R) : IsField (Localization.AtPrime p) := by
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) := by
    refine Ring.KrullDimLE.mk₀ fun I hI ↦ ?_
    have hle : I.comap (algebraMap R (Localization.AtPrime p)) ≤ p := by
      calc I.comap (algebraMap R (Localization.AtPrime p))
          ≤ (IsLocalRing.maximalIdeal _).comap (algebraMap R (Localization.AtPrime p)) :=
            Ideal.comap_mono (IsLocalRing.le_maximalIdeal hI.ne_top)
        _ = p := Localization.AtPrime.under_maximalIdeal (I := p)
    have heq : I.comap (algebraMap R (Localization.AtPrime p)) = p :=
      le_antisymm hle (hp.2 ⟨Ideal.comap_isPrime _ I, bot_le⟩ hle)
    have : I = IsLocalRing.maximalIdeal _ := by
      have h := IsLocalization.map_under p.primeCompl (Localization.AtPrime p) I
      rw [Ideal.under, heq, Localization.AtPrime.map_eq_maximalIdeal] at h
      exact h.symm
    rw [this]
    infer_instance
  exact Ring.KrullDimLE.isField_of_isReduced

end WeilConjectures.TraceFormula.Finiteness
end

end
