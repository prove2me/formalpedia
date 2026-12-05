-- Prove2me | solution 1 for WeilConjectures.Etale.Torsor.hind_add_gind
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:54.102096+00:00
-- url     : https://prove2.me/submissions/1be0b110-a11f-4513-972d-c2613d02bfd2

import Mathlib
import Definitions.hex_65.hex_4d.Def_WeilConjectures_Etale_TorsorDescentAlg

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Torsor.hind_add_gind`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open TensorProduct

namespace WeilConjectures.Etale.Torsor

universe u v w

set_option linter.unusedSectionVars false

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

variable {R S}

variable {ι : Type*} [AddCommGroup ι] [Fintype ι] [DecidableEq ι] (E : TorsorCocycle R S ι)

variable {K : Type*} [Field K]

/-- A cocycle identity for the descended algebra of a torsor cocycle -/
theorem _root_.solution [Module.Flat R S] (ρa ρb : S ⊗[R] descAlg E →+* K) (σ : S ⊗[R] S →+* K)
    (hφ : ∀ c : descAlg E, ρa (1 ⊗ₜ c) = ρb (1 ⊗ₜ c))
    (hσ₁ : ∀ s : S, σ (s ⊗ₜ 1) = ρb (s ⊗ₜ 1)) (hσ₂ : ∀ s : S, σ (1 ⊗ₜ s) = ρa (s ⊗ₜ 1)) :
    hind E ρa + gind E σ = hind E ρb := by
  apply hind_unique
  intro c
  rw [← rho_one_tmul, ← hφ, rho_one_tmul, ← hσ₂, ← hσ₁]
  have hc := (mem_descAlg E).1 c.2 (hind E ρa)
  rw [hc, map_sum]
  simp only [map_mul]
  have := (E.isOrth.map σ).sum_mul_eq (fun a ↦ σ (inl R S
    ((c : ι → S) (hind E ρa + a))))
  simp only [inl_apply] at this
  rw [this]
  rfl

end WeilConjectures.Etale.Torsor
end

end
