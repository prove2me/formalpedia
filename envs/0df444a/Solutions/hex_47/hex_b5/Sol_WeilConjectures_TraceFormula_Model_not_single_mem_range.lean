-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Model.not_single_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T14:54:40.356393+00:00
-- url     : https://prove2.me/submissions/26d04860-cc10-49b1-8ebf-38f903589711

import Mathlib
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Model.not_single_mem_range`

Elementary (reduction modulo ℓ); no published statement was used. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula
  WeilConjectures.TraceFormula.Minimal

universe u

section Nakayama

variable {ℓ : ℕ} [Fact ℓ.Prime] {ν : ℕ} {r : ℕ → ℕ}

/-- A matrix that vanishes modulo `ℓ` cannot produce the basis vector `e_a`: the `a`-th coordinate of `A y` reduces to `0`,
not `1`. -/
theorem _root_.solution {m n : ℕ} {A : Matrix (Fin m) (Fin n) (ZMod (ℓ ^ (ν + 1)))}
    (hA : A.map (resZ ν) = 0) (a : Fin m) (y : Fin n → ZMod (ℓ ^ (ν + 1))) :
    A *ᵥ y ≠ Pi.single a 1 := by
  intro h
  have h1 := congrArg (fun v ↦ resZ ν (v a)) h
  simp only [Pi.single_eq_same, map_one] at h1
  rw [Matrix.mulVec, dotProduct, map_sum] at h1
  have h0 : ∀ b, resZ ν (A a b * y b) = 0 := fun b ↦ by
    rw [map_mul]
    have := congrFun (congrFun hA a) b
    simp only [Matrix.map_apply, Matrix.zero_apply] at this
    rw [this, zero_mul]
  simp only [h0, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

end Nakayama

end WeilConjectures.TraceFormula.Model
