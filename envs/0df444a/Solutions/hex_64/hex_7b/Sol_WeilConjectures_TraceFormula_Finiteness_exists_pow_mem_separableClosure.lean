-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_pow_mem_separableClosure
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:52:04.765736+00:00
-- url     : https://prove2.me/submissions/f780e986-54a9-4f02-9e36-41ed1835c335

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_pow_mem_separableClosure`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open IntermediateField

namespace WeilConjectures.TraceFormula.Finiteness

/-- In a finite extension, a fixed power of the exponential characteristic sends every element into the separable closure -/
theorem _root_.solution (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (q : ℕ) [ExpChar K q] :
    ∃ n : ℕ, ∀ y : L, y ^ q ^ n ∈ separableClosure K L := by
  classical
  have : ExpChar L q := expChar_of_injective_algebraMap (algebraMap K L).injective q
  have hpi := (isPurelyInseparable_iff_pow_mem (separableClosure K L) (E := L) q).1 inferInstance
  let b := Module.finBasis K L
  choose N hN using fun i ↦ hpi (b i)
  refine ⟨Finset.univ.sup N, fun y ↦ ?_⟩
  have key : ∀ i, b i ^ q ^ (Finset.univ.sup N) ∈ separableClosure K L := by
    intro i
    obtain ⟨z, hz⟩ := hN i
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := N) (Finset.mem_univ i))
    rw [hk, pow_add, pow_mul, ← hz]
    exact pow_mem z.2 _
  have h := map_sum (iterateFrobenius L q (Finset.univ.sup N)) (fun i ↦ b.repr y i • b i)
    Finset.univ
  simp only [iterateFrobenius_def, smul_pow] at h
  rw [← b.sum_repr y, h]
  exact sum_mem fun i _ ↦ (separableClosure K L).smul_mem (key i)

end WeilConjectures.TraceFormula.Finiteness
end

end
