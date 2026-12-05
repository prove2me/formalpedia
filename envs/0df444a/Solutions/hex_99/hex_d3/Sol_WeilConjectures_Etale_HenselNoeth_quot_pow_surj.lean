-- Prove2me | solution 1 for WeilConjectures.Etale.HenselNoeth.quot_pow_surj
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:54.146596+00:00
-- url     : https://prove2.me/submissions/ecfa5c5f-6bcc-4e71-93e4-bbea9bde26d0

import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Flat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselNoeth.quot_pow_surj`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale.HenselNoeth

universe u

section Levelwise

variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] (I : Ideal A)

/-- Surjectivity modulo an ideal implies surjectivity modulo its powers -/
theorem _root_.solution (h1 : ∀ s : S, ∃ a : A, s - algebraMap A S a ∈ I.map (algebraMap A S))
    (n : ℕ) (s : S) : ∃ a : A, s - algebraMap A S a ∈ I.map (algebraMap A S) ^ n := by
  induction n generalizing s with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih s
    rw [← Ideal.map_pow] at ha

    have key : ∀ y ∈ (I ^ n).map (algebraMap A S), ∃ a' ∈ I ^ n,
        y - algebraMap A S a' ∈ I.map (algebraMap A S) ^ (n + 1) := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨b, hb, rfl⟩
        exact ⟨b, hb, by simp⟩
      · exact ⟨0, zero_mem _, by simp⟩
      · rintro y z - - ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩
        refine ⟨a₁ + a₂, add_mem ha₁ ha₂, ?_⟩
        rw [map_add, add_sub_add_comm]
        exact add_mem h₁ h₂
      · rintro z y - ⟨a₁, ha₁, h₁⟩
        obtain ⟨b, hb⟩ := h1 z
        refine ⟨b * a₁, Ideal.mul_mem_left _ _ ha₁, ?_⟩
        have : z • y - algebraMap A S (b * a₁) =
            z * (y - algebraMap A S a₁) + (z - algebraMap A S b) * algebraMap A S a₁ := by
          rw [smul_eq_mul, map_mul]; ring
        rw [this]
        refine add_mem (Ideal.mul_mem_left _ _ h₁) ?_
        rw [pow_succ']
        refine Ideal.mul_mem_mul hb ?_
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ ha₁
    obtain ⟨a', -, ha'⟩ := key _ ha
    refine ⟨a + a', ?_⟩
    rw [map_add, ← sub_sub]
    exact ha'

end Levelwise

variable {S : Type u} [CommRing S] (J : Ideal S)

end WeilConjectures.Etale.HenselNoeth
end

end
