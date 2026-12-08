-- Prove2me | solution 1 for CollectiveDFS.exchange_commute_collective
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T23:43:47.243791+00:00
-- url     : https://prove2.me/submissions/e0011316-2293-470a-82a2-235a9a799b62

import Mathlib
import Definitions.hex_b3.hex_f8.Def_CollectiveDFS_exchangeLie
import Definitions.hex_da.hex_e6.Def_CollectiveDFS_partialCasimir
import Definitions.hex_53.hex_ad.Def_CollectiveDFS_szEigenspace

open QAlgorithms CollectiveDFS

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma exchange_mul_onWire {n : ℕ} (a b i : Fin n) (A : Matrix Bool Bool ℂ) :
    exchange a b * onWire i A = onWire (Equiv.swap a b i) A * exchange a b := by
  ext x y
  simp only [Matrix.mul_apply, exchange, onWire, Matrix.of_apply]
  rw [Finset.sum_eq_single (x ∘ Equiv.swap a b)]
  · rw [Finset.sum_eq_single (y ∘ Equiv.swap a b)]
    · have hswap : (x ∘ Equiv.swap a b) ∘ Equiv.swap a b = x := by
        ext k; simp [Function.comp]
      simp only [hswap, ↓reduceIte, one_mul, mul_one, Function.comp_apply, Equiv.swap_apply_self]
      have hiff : (∀ k, k ≠ i → x (Equiv.swap a b k) = y k) ↔
          (∀ k, k ≠ Equiv.swap a b i → x k = y (Equiv.swap a b k)) := by
        constructor
        · intro h k hk
          have hk' : Equiv.swap a b k ≠ i := by
            intro heq; apply hk; rw [← heq, Equiv.swap_apply_self]
          have := h (Equiv.swap a b k) hk'
          simpa using this
        · intro h k hk
          have hk' : Equiv.swap a b k ≠ Equiv.swap a b i := by
            intro heq; exact hk ((Equiv.swap a b).injective heq)
          have := h (Equiv.swap a b k) hk'
          simpa using this
      by_cases hc : ∀ k, k ≠ i → x (Equiv.swap a b k) = y k
      · rw [if_pos hc, if_pos (hiff.mp hc)]
      · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
    · intro z _ hz
      simp [hz]
    · intro hy
      exact absurd (Finset.mem_univ _) hy
  · intro z _ hz
    have hne : x ≠ z ∘ Equiv.swap a b := by
      intro h
      apply hz
      ext k
      have := congrFun h (Equiv.swap a b k)
      simpa using this.symm
    simp [hne]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

private lemma exchange_commute_partialS {n : ℕ} (a b : Fin n) (α : Fin 3) :
    Commute (exchange a b) (partialS n n α) := by
  unfold Commute SemiconjBy partialS
  have hfilt : Finset.univ.filter (fun i : Fin n => (i : ℕ) < n) = Finset.univ := by
    ext i; simp [i.isLt]
  rw [hfilt, Finset.mul_sum, Finset.sum_mul]
  calc ∑ i : Fin n, exchange a b * onWire i (pauli α)
      = ∑ i : Fin n, onWire (Equiv.swap a b i) (pauli α) * exchange a b := by
        refine Finset.sum_congr rfl fun i _ => exchange_mul_onWire a b i (pauli α)
    _ = ∑ i : Fin n, onWire i (pauli α) * exchange a b := by
        exact Equiv.sum_comp (Equiv.swap a b) (fun i => onWire i (pauli α) * exchange a b)

theorem solution (n : ℕ) :
    (∀ a b : Fin n, a ≠ b → ∀ α : Fin 3, Commute (exchange a b) (partialS n n α)) ∧
    (∀ a b : Fin n, a ≠ b → Commute (exchange a b) (partialCasimir n n)) ∧
    (∀ a b : Fin n, a ≠ b → ∀ m2 : ℤ, ∀ ψ ∈ szEigenspace n m2,
      Matrix.toEuclideanLin (exchange a b) ψ ∈ szEigenspace n m2) ∧
    (∀ X ∈ exchangeLie n, ∀ α : Fin 3, Commute X (partialS n n α)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b _ α
    exact exchange_commute_partialS a b α
  · intro a b _
    unfold partialCasimir
    refine Commute.sum_right _ _ _ fun α _ => ?_
    exact ((exchange_commute_partialS a b α).smul_right (1 / 2 : ℂ)).pow_right 2
  · intro a b _ m2 ψ hψ
    simp only [szEigenspace, LinearMap.mem_ker] at hψ ⊢
    set M : Matrix (Qubits n) (Qubits n) ℂ :=
      (1 / 2 : ℂ) • partialS n n 2 - ((m2 : ℂ) / 2) • (1 : Matrix (Qubits n) (Qubits n) ℂ)
    have hcomm : Commute (exchange a b) M :=
      ((exchange_commute_partialS a b 2).smul_right (1 / 2 : ℂ)).sub_right
        ((Commute.one_right _).smul_right ((m2 : ℂ) / 2))
    have hmul : Matrix.toEuclideanLin M (Matrix.toEuclideanLin (exchange a b) ψ) =
        Matrix.toEuclideanLin (exchange a b) (Matrix.toEuclideanLin M ψ) := by
      have h1 : ∀ A B : Matrix (Qubits n) (Qubits n) ℂ,
          Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ψ) =
            Matrix.toEuclideanLin (A * B) ψ := by
        intro A B
        ext x
        simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
      rw [h1 M (exchange a b), h1 (exchange a b) M, hcomm.eq]
    rw [hmul, hψ, map_zero]
  · intro X hX α
    let C : LieSubalgebra ℝ (Matrix (Qubits n) (Qubits n) ℂ) :=
      { carrier := {Y | Commute Y (partialS n n α)}
        zero_mem' := Commute.zero_left _
        add_mem' := fun hx hy => hx.add_left hy
        smul_mem' := fun r _ hx => by
          change Commute (r • _) (partialS n n α)
          exact hx.smul_left r
        lie_mem' := fun {x y} hx hy => by
          change Commute (x * y - y * x) (partialS n n α)
          exact (hx.mul_left hy).sub_left (hy.mul_left hx) }
    have hle : exchangeLie n ≤ C := by
      rw [exchangeLie, LieSubalgebra.lieSpan_le]
      rintro _ ⟨a, b, _, rfl⟩
      exact (exchange_commute_partialS a b α).smul_left Complex.I
    exact hle hX
