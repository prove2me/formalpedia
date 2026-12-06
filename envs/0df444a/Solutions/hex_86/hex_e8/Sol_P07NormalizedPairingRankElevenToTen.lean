-- Prove2me | solution 1 for P07NormalizedPairingRankElevenToTen
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T17:59:52.853404+00:00
-- url     : https://prove2.me/submissions/0d56be38-8655-415e-bebf-0d46a4ab0da4

import Definitions.hex_fc.hex_5d.Def_P07MixedGrid
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace P07RankEleven
open P07FourForm P07FourForm.Gram

abbrev F2 := ZMod 2
abbrev K := Fin 6 ⊕ Fin 4

def ar : Fin 6 → Pair :=
  ![⟨{0,1},by decide⟩, ⟨{0,2},by decide⟩, ⟨{0,3},by decide⟩,
    ⟨{1,2},by decide⟩, ⟨{1,3},by decide⟩, ⟨{2,3},by decide⟩]
def ac : Fin 6 → Pair :=
  ![⟨{2,3},by decide⟩, ⟨{1,3},by decide⟩, ⟨{1,2},by decide⟩,
    ⟨{0,3},by decide⟩, ⟨{0,2},by decide⟩, ⟨{0,1},by decide⟩]
def br : Fin 4 → Pair := ![ab 0 0, ab 0 1, ab 1 0, ab 1 1]
def bc : Fin 4 → Pair := ![ab 1 1, ab 1 0, ab 0 1, ab 0 0]
def r : K → Pair := Sum.elim ar br
def c : K → Pair := Sum.elim ac bc

theorem pairing_symmetric (g : Finset (Fin 8) → F2) (u v : Pair) :
    pairing g u v = pairing g v u := by
  simp [pairing, disjoint_comm, Finset.union_comm]

theorem pairing_diag (g : Finset (Fin 8) → F2) (u : Pair) : pairing g u u = 0 := by
  have hn : ¬ Disjoint u.1 u.1 := by
    simp only [disjoint_self]
    intro h
    have hc := u.2
    rw [h] at hc
    simp at hc
  change (if Disjoint u.1 u.1 then g (u.1 ∪ u.1) else 0) = 0
  rw [if_neg hn]

theorem pivot_quad_zero (g : Finset (Fin 8) → F2) (u : Pair) :
    (∑ i : K, pairing g u (c i) * pairing g (r i) u) = 0 := by
  simp only [Fintype.sum_sum_type, r, c, Sum.elim_inl, Sum.elim_inr,
    Fin.sum_univ_succ, Fin.sum_univ_zero, ar, ac, br, bc, Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp only [pairing_symmetric g _ u]
  have ht : (2 : F2) = 0 := by decide
  ring_nf
  simp [ht]

theorem pivot_bilinear_symmetric (g : Finset (Fin 8) → F2) (u v : Pair) :
    (∑ i : K, pairing g u (c i) * pairing g (r i) v) =
    (∑ i : K, pairing g v (c i) * pairing g (r i) u) := by
  simp only [Fintype.sum_sum_type, r, c, Sum.elim_inl, Sum.elim_inr,
    Fin.sum_univ_succ, Fin.sum_univ_zero, ar, ac, br, bc, Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp only [pairing_symmetric g v, pairing_symmetric g u]
  ring_nf

def q (u v : Pair) : Fin 2 → Pair := ![u,v]
def B (g : Finset (Fin 8) → F2) (u v : Pair) : Matrix K (Fin 2) F2 :=
  fun i j => pairing g (r i) (q u v j)
def C (g : Finset (Fin 8) → F2) (u v : Pair) : Matrix (Fin 2) K F2 :=
  fun i j => pairing g (q u v i) (c j)
def D (g : Finset (Fin 8) → F2) (u v : Pair) : Matrix (Fin 2) (Fin 2) F2 :=
  fun i j => pairing g (q u v i) (q u v j)
def schur (g : Finset (Fin 8) → F2) (u v : Pair) : Matrix (Fin 2) (Fin 2) F2 :=
  D g u v - C g u v * B g u v

theorem schur_det_zero (g : Finset (Fin 8) → F2)
    (hminor : (pairing g).submatrix r c = (1 : Matrix K K F2))
    (hrank : (pairing g).rank ≤ 11) (u v : Pair) : (schur g u v).det = 0 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : K ⊕ Fin 2 → Pair := Sum.elim r (q u v)
  let h : K ⊕ Fin 2 → Pair := Sum.elim c (q u v)
  let N := (pairing g).submatrix f h
  have hblock : N = Matrix.fromBlocks 1 (B g u v) (C g u v) (D g u v) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hh := congrFun (congrFun hminor i) j
        simpa [N, f, h] using hh
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j => rfl
  have hdet : N.det = 0 := by
    by_contra hne
    have hfull := Matrix.rank_of_det_ne_zero hne
    have hle := Matrix.rank_submatrix_le (pairing g) f h
    change N.rank ≤ (pairing g).rank at hle
    simp only [Fintype.card_sum, Fintype.card_fin] at hfull
    omega
  rw [hblock, Matrix.det_fromBlocks_one₁₁] at hdet
  exact hdet

theorem schur00 (g : Finset (Fin 8) → F2) (u v : Pair) : schur g u v 0 0 = 0 := by
  simp only [schur, Matrix.sub_apply, Matrix.mul_apply, D, C, B, q, Matrix.cons_val_zero]
  rw [pairing_diag, pivot_quad_zero]
  simp

theorem schur11 (g : Finset (Fin 8) → F2) (u v : Pair) : schur g u v 1 1 = 0 := by
  simp only [schur, Matrix.sub_apply, Matrix.mul_apply, D, C, B, q,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [pairing_diag, pivot_quad_zero]
  simp

theorem schur_symm (g : Finset (Fin 8) → F2) (u v : Pair) :
    schur g u v 1 0 = schur g u v 0 1 := by
  simp only [schur, Matrix.sub_apply, Matrix.mul_apply, D, C, B, q,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  change pairing g v u - (∑ j : K, pairing g v (c j) * pairing g (r j) u) =
    pairing g u v - (∑ j : K, pairing g u (c j) * pairing g (r j) v)
  rw [pairing_symmetric g v u, pivot_bilinear_symmetric g v u]

theorem schur01 (g : Finset (Fin 8) → F2)
    (hminor : (pairing g).submatrix r c = (1 : Matrix K K F2))
    (hrank : (pairing g).rank ≤ 11) (u v : Pair) : schur g u v 0 1 = 0 := by
  have hh := schur_det_zero g hminor hrank u v
  have hp : schur g u v 0 1 * schur g u v 0 1 = 0 := by
    rw [Matrix.det_fin_two, schur00, schur11, schur_symm] at hh
    simpa using hh
  exact mul_self_eq_zero.mp hp

theorem rank_eleven_factor (g : Finset (Fin 8) → F2)
    (hminor : (pairing g).submatrix r c = (1 : Matrix K K F2))
    (hrank : (pairing g).rank ≤ 11) (u v : Pair) :
    pairing g u v = ∑ i : K, pairing g u (c i) * pairing g (r i) v := by
  have hs := schur01 g hminor hrank u v
  have hh : pairing g u v -
      (∑ i : K, pairing g u (c i) * pairing g (r i) v) = 0 := by
    simpa [schur, D, C, B, q, Matrix.mul_apply] using hs
  exact sub_eq_zero.mp hh

theorem rank_eleven_to_ten
    (g : Finset (Fin 8) → F2)
    (hA : g {0,1,2,3} = 1) (hAB : g {0,1,4,5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0,1,2,3} : Finset (Fin 8))).card = 3 → g s = 0)
    (hrank : (pairing g).rank ≤ 11) : (pairing g).rank ≤ 10 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have shape : ∀ i j : K,
      let x := (r i).1
      let y := (c j).1
      if i = j then
        Disjoint x y ∧ (x ∪ y = {0,1,2,3} ∨ x ∪ y = {0,1,4,5})
      else
        ¬Disjoint x y ∨
          (Disjoint x y ∧ (x ∪ y).card = 4 ∧
            ((x ∪ y) ∩ ({0,1,2,3} : Finset (Fin 8))).card = 3) := by decide
  have hminor : (pairing g).submatrix r c = (1 : Matrix K K F2) := by
    ext i j
    by_cases hij : i = j
    · have hh := shape i j
      simp only [hij, ↓reduceIte] at hh
      rcases hh with ⟨hd, he⟩
      simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing, hd]
      rcases he with he | he
      · simpa only [he] using hA
      · simpa only [he] using hAB
    · have hh := shape i j
      simp only [hij, ↓reduceIte] at hh
      simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing]
      rcases hh with hn | ⟨hd, hc, hcount⟩
      · simp [hn]
      · simp only [hd, ↓reduceIte]
        exact h3 _ hc hcount
  let L : Matrix Pair K F2 := fun u i => pairing g u (c i)
  let R : Matrix K Pair F2 := fun i v => pairing g (r i) v
  have hm : pairing g = L * R := by
    ext u v
    change pairing g u v = ∑ i : K, pairing g u (c i) * pairing g (r i) v
    exact rank_eleven_factor g hminor hrank u v
  calc
    (pairing g).rank = (L * R).rank := by rw [hm]
    _ ≤ L.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card K := Matrix.rank_le_card_width _
    _ = 10 := by simp [K, Fintype.card_sum]

end P07RankEleven

theorem solution : ∀ (g : Finset (Fin 8) → ZMod 2),
    g {0,1,2,3} = 1 → g {0,1,4,5} = 1 →
    (∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0,1,2,3} : Finset (Fin 8))).card = 3 → g s = 0) →
    (P07FourForm.pairing g).rank ≤ 11 → (P07FourForm.pairing g).rank ≤ 10 := by
  exact P07RankEleven.rank_eleven_to_ten

#print axioms solution
