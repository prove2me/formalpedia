-- Prove2me | solution 1 for WeilConjectures.Etale.eq_of_le_of_comap_eq_of_range_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:27.214187+00:00
-- url     : https://prove2.me/submissions/78a7fbac-8c69-457d-bd08-eb0c6e57eea1

import Mathlib
import Theorems.hex_31.hex_b5.Thm_WeilConjectures_Etale_exists_notMem_mul_mem_map_of_range_etale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.eq_of_le_of_comap_eq_of_range_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

namespace WeilConjectures.Etale

/-- Incomparability for unions of images of étale algebras -/
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S]
    (hS : ∀ s : S, ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (φ : B →ₐ[R] S), s ∈ φ.range)
    (Q₁ Q₂ : Ideal S) [Q₁.IsPrime] [Q₂.IsPrime] (hle : Q₁ ≤ Q₂)
    (hc : Q₁.comap (algebraMap R S) = Q₂.comap (algebraMap R S)) : Q₁ = Q₂ := by
  refine le_antisymm hle fun s hs ↦ ?_
  obtain ⟨u, hu, hus⟩ := exists_notMem_mul_mem_map_of_range_etale hS Q₂ hs
  have h1 : u * s ∈ Q₁ := by
    rw [← hc] at hus
    exact Ideal.map_comap_le hus
  exact (Ideal.IsPrime.mem_or_mem inferInstance h1).resolve_left fun h ↦ hu (hle h)

end WeilConjectures.Etale
end

end
