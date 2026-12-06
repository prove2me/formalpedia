-- Prove2me | solution 1 for P07EffectiveEightQuarticRankSpectrumInclusion
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T18:43:14.869265+00:00
-- url     : https://prove2.me/submissions/b76c117d-89e9-4202-8282-ab24cd101c95

import Theorems.hex_4b.hex_3e.Thm_P07EffectiveEightQuarticMultiplicationRankAtLeastThirty
import Theorems.hex_18.hex_2b.Thm_P07EightVariableQuarticRankUpperBound
import Theorems.hex_eb.hex_14.Thm_P07EffectiveEightQuarticMultiplicationRankFormula
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace P07BlockRank
abbrev F2 := ZMod 2
variable {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

def submoduleProductEquiv {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module F2 V] [Module F2 W] (U : Submodule F2 V) (T : Submodule F2 W) :
    (U.prod T) ≃ₗ[F2] U × T where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun x := ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_block_diagonal (A : Matrix m n F2) (B : Matrix p q F2) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  let bin := (Pi.basisFun F2 n).prod (Pi.basisFun F2 q)
  let bout := (Pi.basisFun F2 m).prod (Pi.basisFun F2 p)
  have hmat : LinearMap.toMatrix bin bout (A.mulVecLin.prodMap B.mulVecLin) =
      Matrix.fromBlocks A 0 0 B := by
    ext (i | i) (j | j) <;> simp [bin, bout, LinearMap.toMatrix_apply]
  rw [← hmat, Matrix.rank_eq_finrank_range_toLin _ bout bin, Matrix.toLin_toMatrix]
  rw [LinearMap.range_prodMap]
  calc
    _ = Module.finrank F2 (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin) :=
      (submoduleProductEquiv _ _).finrank_eq
    _ = A.rank + B.rank := by rw [Module.finrank_prod]; rfl

end P07BlockRank

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace P07AlternatingSchur
open Matrix
abbrev F2 := ZMod 2
variable {n : Type} [Fintype n] [DecidableEq n]

def J : Matrix (Fin 2) (Fin 2) F2 := ![![0,1],![1,0]]

theorem two_zero (x : F2) : x + x = 0 := by
  have h : ∀ x : F2, x + x = 0 := by decide
  exact h x

theorem matrix_two_zero {a b : Type} (M : Matrix a b F2) : M + M = 0 := by
  ext i j
  exact two_zero (M i j)

theorem J_square : J * J = 1 := by decide

theorem J_rank : J.rank = 2 := by
  have hlo := Matrix.rank_mul_le_left J J
  rw [J_square, Matrix.rank_one] at hlo
  have hhi := Matrix.rank_le_card_width J
  simp only [Fintype.card_fin] at hlo hhi
  omega

private theorem rank_left_involution {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq a] (X : Matrix a a F2) (M : Matrix a b F2) (h : X * X = 1) :
    (X * M).rank = M.rank := by
  apply le_antisymm (Matrix.rank_mul_le_right X M)
  have hr := Matrix.rank_mul_le_right X (X * M)
  simpa only [← Matrix.mul_assoc, h, Matrix.one_mul] using hr

private theorem rank_right_involution {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq b] (M : Matrix a b F2) (X : Matrix b b F2) (h : X * X = 1) :
    (M * X).rank = M.rank := by
  apply le_antisymm (Matrix.rank_mul_le_left M X)
  have hr := Matrix.rank_mul_le_left (M * X) X
  simpa only [Matrix.mul_assoc, h, Matrix.mul_one] using hr

def schur (B : Matrix (Fin 2) n F2) (D : Matrix n n F2) : Matrix n n F2 :=
  D + B.transpose * J * B

theorem J_transpose : J.transpose = J := by decide

theorem schur_symmetric (B : Matrix (Fin 2) n F2) (D : Matrix n n F2)
    (hD : D.transpose = D) : (schur B D).transpose = schur B D := by
  simp [schur, Matrix.transpose_add, Matrix.transpose_mul, J_transpose, hD, Matrix.mul_assoc]

theorem schur_diagonal_zero (B : Matrix (Fin 2) n F2) (D : Matrix n n F2)
    (hD : ∀ i, D i i = 0) : ∀ i, schur B D i i = 0 := by
  intro i
  have hc : (B.transpose * J * B) i i = 0 := by
    have hv0 : (B.transpose * J) i 0 = B 1 i := by
      change (∑ k : Fin 2, B k i * J k 0) = B 1 i
      simp [Fin.sum_univ_succ, J]
    have hv1 : (B.transpose * J) i 1 = B 0 i := by
      change (∑ k : Fin 2, B k i * J k 1) = B 0 i
      simp [Fin.sum_univ_succ, J]
    change (∑ k : Fin 2, (B.transpose * J) i k * B k i) = 0
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (B.transpose * J) i 0 * B 0 i + (B.transpose * J) i 1 * B 1 i = 0
    rw [hv0, hv1, mul_comm (B 1 i) (B 0 i), two_zero]
  simp [schur, hD, hc]

theorem schur_rank (B : Matrix (Fin 2) n F2) (D : Matrix n n F2) :
    (Matrix.fromBlocks J B B.transpose D).rank = 2 + (schur B D).rank := by
  let L : Matrix ((Fin 2) ⊕ n) ((Fin 2) ⊕ n) F2 :=
    Matrix.fromBlocks 1 0 (B.transpose * J) 1
  let R : Matrix ((Fin 2) ⊕ n) ((Fin 2) ⊕ n) F2 :=
    Matrix.fromBlocks 1 (J * B) 0 1
  have hL : L * L = 1 := by
    simp only [L, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, matrix_two_zero, Matrix.fromBlocks_one]
  have hR : R * R = 1 := by
    simp only [R, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, matrix_two_zero, Matrix.fromBlocks_one]
  have hJB : J * (J * B) = B := by
    rw [← Matrix.mul_assoc, J_square, Matrix.one_mul]
  have hdiag : L * Matrix.fromBlocks J B B.transpose D * R =
      Matrix.fromBlocks J 0 0 (schur B D) := by
    simp only [L, R, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc, J_square, hJB, matrix_two_zero, schur, add_comm]
  have hrank := congrArg (fun M => M.rank) hdiag
  rw [rank_right_involution _ R hR, rank_left_involution L _ hL,
    P07BlockRank.rank_block_diagonal, J_rank] at hrank
  exact hrank

end P07AlternatingSchur

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace P07AlternatingEven
open Matrix P07AlternatingSchur

private theorem even_aux (k : ℕ) : ∀ (α : Type) [Fintype α] [DecidableEq α],
    Fintype.card α = k → ∀ M : Matrix α α F2,
      (∀ i j, M i j = M j i) → (∀ i, M i i = 0) → Even M.rank := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro α _ _ hk M hsym hdiag
    by_cases hz : M = 0
    · rw [hz, Matrix.rank_zero]
      exact ⟨0, rfl⟩
    have hex : ∃ x y, M x y ≠ 0 := by
      by_contra hn
      push_neg at hn
      apply hz
      ext x y
      simpa using hn x y
    obtain ⟨x, y, hne⟩ := hex
    have hxy : x ≠ y := by
      intro h
      subst y
      exact hne (hdiag x)
    have hxyone : M x y = 1 := by
      have h : ∀ a : F2, a = 0 ∨ a = 1 := by decide
      rcases h (M x y) with h0 | h1
      · exact False.elim (hne h0)
      · exact h1
    let f : Fin 2 → α := ![x, y]
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    let Rest := {z : α // z ∉ Set.range f}
    let E : (Fin 2 ⊕ Rest) ≃ α :=
      (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl Rest)).trans
        (Equiv.sumCompl (fun z => z ∈ Set.range f))
    have eleft (i : Fin 2) : E (Sum.inl i) = f i := by rfl
    have eright (i : Rest) : E (Sum.inr i) = i.1 := by rfl
    have hlt : Fintype.card Rest < k := by
      rw [← hk]
      apply Fintype.card_subtype_lt (x := x)
      exact not_not.mpr ⟨0, rfl⟩
    let B : Matrix (Fin 2) Rest F2 := fun i j => M (f i) j.1
    let D : Matrix Rest Rest F2 := fun i j => M i.1 j.1
    have hD : D.transpose = D := by
      ext i j
      exact hsym j.1 i.1
    have hd : ∀ i, D i i = 0 := fun i => hdiag i.1
    have hblock : M.submatrix E E = Matrix.fromBlocks J B B.transpose D := by
      ext (i | i) (j | j)
      · simp only [Matrix.submatrix_apply, eleft, Matrix.fromBlocks_apply₁₁]
        fin_cases i <;> fin_cases j <;> simp [f, J, hdiag, hxyone, hsym y x]
      · change M (E (Sum.inl i)) (E (Sum.inr j)) = B i j
        rw [eleft, eright]
      · simp only [Matrix.submatrix_apply, eright, eleft, Matrix.fromBlocks_apply₂₁,
          Matrix.transpose_apply, B]
        exact hsym _ _
      · change M (E (Sum.inr i)) (E (Sum.inr j)) = D i j
        rw [eright, eright]
    have heven := ih (Fintype.card Rest) hlt Rest rfl (schur B D)
      (fun i j => by have h := congrFun (congrFun (schur_symmetric B D hD) i) j; exact h.symm)
      (schur_diagonal_zero B D hd)
    have hrank := Matrix.rank_submatrix M E E
    rw [hblock, schur_rank] at hrank
    rw [← hrank]
    exact even_two.add heven

theorem alternating_rank_even {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α F2)
    (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0) : Even M.rank :=
  even_aux (Fintype.card α) α rfl M hsym hdiag

end P07AlternatingEven

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace P07PairingEven
open P07FourForm

theorem pairing_rank_even (g : Finset (Fin 8) → ZMod 2) : Even (pairing g).rank := by
  apply P07AlternatingEven.alternating_rank_even
  · intro a b
    simp [pairing, disjoint_comm, Finset.union_comm]
  · intro a
    have hn : ¬Disjoint a.1 a.1 := by
      intro h
      have he : a.1 = ∅ := disjoint_self.mp h
      have hc := a.2
      rw [he] at hc
      simp at hc
    change (if Disjoint a.1 a.1 then g (a.1 ∪ a.1) else 0) = 0
    rw [if_neg hn]

end P07PairingEven

theorem solution (f : Finset (Fin 8) → ZMod 2)
    (heff : Module.finrank (ZMod 2)
      (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8) :
    (P07GlobalUpper.multiplication f).rank = 30 ∨
    (P07GlobalUpper.multiplication f).rank = 32 ∨
    (P07GlobalUpper.multiplication f).rank = 34 ∨
    (P07GlobalUpper.multiplication f).rank = 36 ∨
    (P07GlobalUpper.multiplication f).rank = 38 ∨
    (P07GlobalUpper.multiplication f).rank = 40 ∨
    (P07GlobalUpper.multiplication f).rank = 42 ∨
    (P07GlobalUpper.multiplication f).rank = 44 ∨
    (P07GlobalUpper.multiplication f).rank = 46 := by
  have hlo := P07EffectiveEightQuarticMultiplicationRankAtLeastThirty f heff
  have hhi := P07EightVariableQuarticRankUpperBound f
  have hformula := P07EffectiveEightQuarticMultiplicationRankFormula f heff
  have heven : Even (P07GlobalUpper.multiplication f).rank := by
    rw [hformula]
    exact (show Even (18 : ℕ) by decide).add
      (P07PairingEven.pairing_rank_even (fun s => f (Finset.univ \ s)))
  obtain ⟨k, hk⟩ := heven
  omega

#print axioms solution
