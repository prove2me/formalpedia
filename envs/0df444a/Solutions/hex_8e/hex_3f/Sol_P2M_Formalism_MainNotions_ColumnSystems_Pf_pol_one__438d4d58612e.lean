-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ColumnSystems_Pf_pol_one__438d4d58612e
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:41:56.269547+00:00
-- url     : https://prove2.me/submissions/15c04d2b-5f33-48c5-bf71-d604eb37c3ac

import Mathlib.RingTheory.MvPolynomial.Basic

set_option autoImplicit false
noncomputable section
open MvPolynomial
variable {K : Type} [CommRing K] {ι : Type} {n : ℕ}

theorem solution : (1 : MvPolynomial (ι × Fin n) K) ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = 0} := by
  change MvPolynomial.monomial 0 (1 : K) ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = 0}
  rw [MvPolynomial.monomial_mem_restrictSupport]
  left
  intro i
  simp

#print axioms solution
