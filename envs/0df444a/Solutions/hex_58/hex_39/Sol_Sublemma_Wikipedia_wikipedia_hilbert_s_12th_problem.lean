-- Prove2me | solution 1 for Sublemma.Wikipedia.wikipedia_hilbert_s_12th_problem
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:56:36.897476+00:00
-- url     : https://prove2.me/submissions/b9cbbfca-50aa-4d46-8a69-53dcd3d875bd

import Mathlib

set_option autoImplicit false

/-!
# Cyclotomic extensions of `ℚ` are abelian

This is `IsCyclotomicExtension.isAbelianGalois`: a cyclotomic extension is Galois with commutative
Galois group.
-/

-- Problem: Wikipedia, Hilbert's twelfth problem (the Kronecker–Weber direction over ℚ)
-- Credit: @SulkBash

theorem solution : ∀ (L : Type) [Field L] [Algebra ℚ L] (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ L], IsAbelianGalois ℚ L := by
  intro L _ _ n _ _
  exact IsCyclotomicExtension.isAbelianGalois {n} ℚ L
