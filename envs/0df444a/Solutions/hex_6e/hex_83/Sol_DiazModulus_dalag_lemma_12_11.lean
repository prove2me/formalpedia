-- Prove2me | solution 1 for DiazModulus.dalag_lemma_12_11
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-11-30T06:48:28.202219+00:00
-- url     : https://prove2.me/submissions/36038461-e35b-4456-b0c4-a01bdbf713e6

import Mathlib
import Definitions.hex_38.hex_06.Def_DiazModulus

open Complex ComplexConjugate

/-! # DALAG Lemma 12.11

Let `M` be a `d × ℓ` matrix whose entries are bilinear forms `Σₛ Σₜ m_ijst Xₛ Yₜ` in two sets of variables
`X₀, …, X_S` and `Y₀, …, Y_T`, with coefficients in a commutative ring `k`. Then `M = A B` with `A` a matrix whose
entries are linear forms in the `X`'s and `B` a matrix whose entries are linear forms in the `Y`'s.

As in the printed proof, `A` is the block row `(X₀ I_d, …, X_S I_d)`, of size `d × (S + 1) d`, and `B` is the block
column whose block `s` is the `d × ℓ` matrix with entries `Σₜ m_ijst Yₜ`. Then the `(i, j)` entry of `A B` is
`Σₛ Xₛ Σₜ m_ijst Yₜ`, the `(i, j)` entry of `M`. The inner index is a pair `(s, i')`, enumerated by
`Fin ((S + 1) * d)`. No property of a field is used. -/

open DiazModulus in
theorem solution {k : Type*} [CommRing k] {d l S T : ℕ}
    (m : Fin d → Fin l → Fin (S + 1) → Fin (T + 1) → k) :
    ∃ (c : ℕ) (A : Matrix (Fin d) (Fin c) (MvPolynomial (Fin (S + 1) ⊕ Fin (T + 1)) k))
      (B : Matrix (Fin c) (Fin l) (MvPolynomial (Fin (S + 1) ⊕ Fin (T + 1)) k)),
      (∀ i a, ∃ f : Fin (S + 1) → k, A i a = ∑ s, MvPolynomial.C (f s) * MvPolynomial.X (Sum.inl s)) ∧
      (∀ a j, ∃ g : Fin (T + 1) → k, B a j = ∑ t, MvPolynomial.C (g t) * MvPolynomial.X (Sum.inr t)) ∧
      A * B = Matrix.of fun i j => ∑ s, ∑ t,
        MvPolynomial.C (m i j s t) * MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr t) := by
  classical
  -- inner index (s, i′) ∈ Fin (S + 1) × Fin d, as in the printed A = (X₀I_d, …, X_S I_d)
  let e : Fin (S + 1) × Fin d ≃ Fin ((S + 1) * d) := finProdFinEquiv
  let A : Matrix (Fin d) (Fin ((S + 1) * d)) (MvPolynomial (Fin (S + 1) ⊕ Fin (T + 1)) k) :=
    fun i a => if i = (e.symm a).2 then MvPolynomial.X (Sum.inl (e.symm a).1) else 0
  let B : Matrix (Fin ((S + 1) * d)) (Fin l) (MvPolynomial (Fin (S + 1) ⊕ Fin (T + 1)) k) :=
    fun a j => ∑ t, MvPolynomial.C (m (e.symm a).2 j (e.symm a).1 t) * MvPolynomial.X (Sum.inr t)
  refine ⟨(S + 1) * d, A, B, fun i a => ?_, fun a j => ⟨_, rfl⟩, ?_⟩
  · by_cases h : i = (e.symm a).2
    · refine ⟨fun s => if s = (e.symm a).1 then 1 else 0, ?_⟩
      simp [A, h]
    · exact ⟨0, by simp [A, h]⟩
  · ext i j
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, A, B, Equiv.symm_apply_apply, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp [Finset.mul_sum, mul_assoc, mul_left_comm]
