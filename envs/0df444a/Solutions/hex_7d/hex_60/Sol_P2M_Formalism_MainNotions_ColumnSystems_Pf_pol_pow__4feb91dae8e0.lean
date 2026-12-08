-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ColumnSystems_Pf_pol_pow__4feb91dae8e0
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:49:34.792649+00:00
-- url     : https://prove2.me/submissions/d7a9f0d9-c03a-477d-9561-aa1afd1ab02c

import Mathlib.RingTheory.MvPolynomial.Basic

set_option autoImplicit false
noncomputable section
open MvPolynomial
variable {K : Type} [CommRing K] {ι : Type} {n : ℕ}

private theorem batchPolOne : (1 : MvPolynomial (ι × Fin n) K) ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = 0} := by
  change MvPolynomial.monomial 0 (1 : K) ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = 0}
  rw [MvPolynomial.monomial_mem_restrictSupport]
  left
  intro i
  simp

private theorem batchPolMul {d e : ι → ℕ} {p q : MvPolynomial (ι × Fin n) K}
    (hp : p ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = d i}) (hq : q ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = e i}) : p * q ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = (d + e) i} := by
  classical
  rw [MvPolynomial.mem_restrictSupport_iff] at hp hq ⊢
  intro m hm i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
  simpa [Finset.sum_add_distrib] using congrArg₂ Nat.add (hp ha i) (hq hb i)

theorem solution {d : ι → ℕ} {P : MvPolynomial (ι × Fin n) K}
    (h : P ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = d i}) (k : ℕ) :
    P ^ k ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = (k • d) i} := by
  induction k with
  | zero => simpa using (batchPolOne (K := K) (ι := ι) (n := n))
  | succ k ih =>
    rw [pow_succ]
    simpa [succ_nsmul, Nat.add_mul] using (batchPolMul ih h)

#print axioms solution
