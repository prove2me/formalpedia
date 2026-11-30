-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.norm_P_ideals_are_lines
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:24:02.824109+00:00
-- url     : https://prove2.me/submissions/4b352541-6d00-406c-9815-0ecdb7852306

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.Basic

namespace RamanujanLiftTower136.Tower.RI136

variable {k : Type} [Field k]

/-- column `j` of a 2×2 matrix -/
def col (M : Matrix (Fin 2) (Fin 2) k) (j : Fin 2) : Fin 2 → k := fun i => M i j

/-- the matrix with column `c` equal to `v` and the other column zero -/
def E (v : Fin 2 → k) (c : Fin 2) : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j => if j = c then v i else 0

lemma col_mul (M A : Matrix (Fin 2) (Fin 2) k) (j : Fin 2) :
    col (M * A) j = ∑ m, A m j • col M m := by
  funext i
  simp [col, Matrix.mul_apply, Finset.sum_apply, mul_comm]

lemma colSet_mul (W : Submodule k (Fin 2 → k)) (M A : Matrix (Fin 2) (Fin 2) k)
    (h : ∀ j, col M j ∈ W) (j : Fin 2) : col (M * A) j ∈ W := by
  rw [col_mul]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (h m)

lemma decomp (M : Matrix (Fin 2) (Fin 2) k) : M = E (col M 0) 0 + E (col M 1) 1 := by
  ext i j; fin_cases j <;> simp [E, col]

lemma col_E (v : Fin 2 → k) (c j : Fin 2) : col (E v c) j = if j = c then v else 0 := by
  funext i; by_cases h : j = c <;> simp [E, col, h]

lemma E_add (v w : Fin 2 → k) (c : Fin 2) : E (v + w) c = E v c + E w c := by
  ext i j; by_cases h : j = c <;> simp [E, h]

lemma E_smul (a : k) (v : Fin 2 → k) (c : Fin 2) :
    E (a • v) c = E v c * (Matrix.diagonal fun _ => a) := by
  ext i j; by_cases h : j = c <;> simp [E, h, Matrix.mul_diagonal, mul_comm]

lemma E_col (M : Matrix (Fin 2) (Fin 2) k) (j c : Fin 2) :
    E (col M j) c = M * Matrix.single j c 1 := by
  ext i l; by_cases h : l = c
  · subst h; fin_cases j <;> simp [E, col, Matrix.mul_apply, Matrix.single_apply]
  · have h' : c ≠ l := fun e => h e.symm
    simp [E, col, h, h', Matrix.mul_apply, Matrix.single_apply]

/-- Every right ideal of `M₂(k)` is the set of matrices whose columns lie in a subspace. -/
theorem right_ideal_eq (S : AddSubgroup (Matrix (Fin 2) (Fin 2) k))
    (hS : ∀ M ∈ S, ∀ A, M * A ∈ S) :
    ∀ M, M ∈ S ↔ ∀ j, col M j ∈ Submodule.span k {v | ∃ N ∈ S, ∃ j, col N j = v} := by
  set W := Submodule.span k {v | ∃ N ∈ S, ∃ j, col N j = v}
  let T : Submodule k (Fin 2 → k) :=
    { carrier := {v | ∀ c, E v c ∈ S}
      add_mem' := by
        intro v w hv hw c; rw [E_add]; exact S.add_mem (hv c) (hw c)
      zero_mem' := by
        intro c
        have : E (0 : Fin 2 → k) c = 0 := by ext i j; by_cases h : j = c <;> simp [E, h]
        rw [this]; exact S.zero_mem
      smul_mem' := by
        intro a v hv c; rw [E_smul]; exact hS _ (hv c) _ }
  have hWT : W ≤ T := by
    rw [Submodule.span_le]
    rintro _ ⟨N, hN, j, rfl⟩ c
    show E (col N j) c ∈ S
    rw [E_col]; exact hS _ hN _
  intro M
  constructor
  · intro hM j; exact Submodule.subset_span ⟨M, hM, j, rfl⟩
  · intro h
    rw [decomp M]
    exact S.add_mem (hWT (h 0) 0) (hWT (h 1) 1)

/-- The column set of a subspace determines the subspace. -/
lemma colSet_inj (L L' : Submodule k (Fin 2 → k))
    (h : ∀ M, (∀ j, col M j ∈ L) ↔ (∀ j, col M j ∈ L')) : L = L' := by
  have key : ∀ (L L' : Submodule k (Fin 2 → k)),
      (∀ M, (∀ j, col M j ∈ L) → (∀ j, col M j ∈ L')) → L ≤ L' := by
    intro L L' h v hv
    have := h (E v 0) (fun j => by
      rw [col_E]; split_ifs
      · exact hv
      · exact L.zero_mem) 0
    rwa [col_E, if_pos rfl] at this
  exact le_antisymm (key L L' fun M => (h M).1) (key L' L fun M => (h M).2)

/-- Column sets are equivalent to pairs of vectors of the subspace. -/
def colEquiv (L : Submodule k (Fin 2 → k)) :
    {M : Matrix (Fin 2) (Fin 2) k // ∀ j, col M j ∈ L} ≃ (Fin 2 → L) where
  toFun M := fun j => ⟨col M.1 j, M.2 j⟩
  invFun v := ⟨Matrix.of fun i j => (v j : Fin 2 → k) i, fun j => by
    have : col (Matrix.of fun i j => (v j : Fin 2 → k) i) j = v j := by funext i; simp [col]
    rw [this]; exact (v j).2⟩
  left_inv M := by ext i j; simp [col]
  right_inv v := by funext j; ext i; simp [col]

lemma card_colSet [Fintype k] (L : Submodule k (Fin 2 → k)) :
    Nat.card {M : Matrix (Fin 2) (Fin 2) k // ∀ j, col M j ∈ L} =
      (Fintype.card k) ^ (2 * Module.finrank k L) := by
  classical
  rw [Nat.card_congr (colEquiv L), Nat.card_fun, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := k) (V := L), Nat.card_fin, ← pow_mul, mul_comm]

end RamanujanLiftTower136.Tower.RI136

open RamanujanLiftTower136.Tower.RI136 in
theorem RamanujanLiftTower136.Tower.RI136.main (p : ℕ) [Fact p.Prime] :
    (∀ L : Submodule (ZMod p) (Fin 2 → ZMod p), Module.finrank (ZMod p) L = 1 →
      (∀ M N : Matrix (Fin 2) (Fin 2) (ZMod p), (∀ j, (fun i => M i j) ∈ L) →
        (∀ j, (fun i => N i j) ∈ L) → ∀ j, (fun i => (M + N) i j) ∈ L) ∧
      (∀ M A : Matrix (Fin 2) (Fin 2) (ZMod p), (∀ j, (fun i => M i j) ∈ L) →
        ∀ j, (fun i => (M * A) i j) ∈ L) ∧
      Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod p) // ∀ j, (fun i => M i j) ∈ L} = p ^ 2) ∧
    (∀ S : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)), (∀ M ∈ S, ∀ A, M * A ∈ S) →
      Nat.card S = p ^ 2 →
      ∃! L : Submodule (ZMod p) (Fin 2 → ZMod p), Module.finrank (ZMod p) L = 1 ∧
        ∀ M, M ∈ S ↔ ∀ j, (fun i => M i j) ∈ L) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  refine ⟨fun L hL => ⟨fun M N hM hN j => ?_, fun M A hM j => colSet_mul (k := ZMod p) L M A hM j, ?_⟩, ?_⟩
  · have : (fun i => (M + N) i j) = (fun i => M i j) + (fun i => N i j) := by funext i; simp
    rw [this]; exact L.add_mem (hM j) (hN j)
  · have := card_colSet L
    rw [hL, ZMod.card] at this
    exact this
  · intro S hS hcard
    set W := Submodule.span (ZMod p) {v | ∃ N ∈ S, ∃ j, col N j = v}
    have hmem := right_ideal_eq S hS
    have hc : Nat.card S = Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod p) // ∀ j, col M j ∈ W} :=
      Nat.card_congr (Equiv.subtypeEquivRight hmem)
    rw [card_colSet, ZMod.card, hcard] at hc
    have hW : Module.finrank (ZMod p) W = 1 := by
      have := Nat.pow_right_injective (Fact.out : p.Prime).two_le hc.symm
      omega
    refine ⟨W, ⟨hW, hmem⟩, ?_⟩
    rintro L ⟨-, hL⟩
    exact colSet_inj L W fun M => by
      rw [← hmem M]; exact (hL M).symm

theorem solution :
    ∀ (p : ℕ) [Fact p.Prime],
    (∀ L : Submodule (ZMod p) (Fin 2 → ZMod p), Module.finrank (ZMod p) L = 1 →
      (∀ M N : Matrix (Fin 2) (Fin 2) (ZMod p), (∀ j, (fun i => M i j) ∈ L) →
        (∀ j, (fun i => N i j) ∈ L) → ∀ j, (fun i => (M + N) i j) ∈ L) ∧
      (∀ M A : Matrix (Fin 2) (Fin 2) (ZMod p), (∀ j, (fun i => M i j) ∈ L) →
        ∀ j, (fun i => (M * A) i j) ∈ L) ∧
      Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod p) // ∀ j, (fun i => M i j) ∈ L} = p ^ 2) ∧
    (∀ S : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)), (∀ M ∈ S, ∀ A, M * A ∈ S) →
      Nat.card S = p ^ 2 →
      ∃! L : Submodule (ZMod p) (Fin 2 → ZMod p), Module.finrank (ZMod p) L = 1 ∧
        ∀ M, M ∈ S ↔ ∀ j, (fun i => M i j) ∈ L) := fun p _ =>
  RamanujanLiftTower136.Tower.RI136.main p
