-- Prove2me | solution 1 for P07RankTenMixedRowsFactor
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T15:59:27.641271+00:00
-- url     : https://prove2.me/submissions/e1d6a53b-42f9-4ff5-9db1-7a1ae82c2f06

import Theorems.hex_2b.hex_b5.Thm_P07RankTenMixedGridFactors
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07Pivot

/-- A rank-bounded matrix with an identity minor factors through its pivots. -/
theorem factor_of_identity_minor
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι (ZMod 2)) (r c : κ → ι)
    (hminor : M.submatrix r c = 1) (hrank : M.rank ≤ Fintype.card κ) :
    ∀ u v : ι, M u v = ∑ i : κ, M u (c i) * M (r i) v := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro u v
  let f : κ ⊕ Unit → ι := Sum.elim r (fun _ => u)
  let g : κ ⊕ Unit → ι := Sum.elim c (fun _ => v)
  let N := M.submatrix f g
  let B : Matrix κ Unit (ZMod 2) := fun i _ => M (r i) v
  let C : Matrix Unit κ (ZMod 2) := fun _ i => M u (c i)
  let D : Matrix Unit Unit (ZMod 2) := fun _ _ => M u v
  have hblock : N = Matrix.fromBlocks 1 B C D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have h := congrFun (congrFun hminor i) j
        simpa [N, f, g] using h
      | inr j => cases j; rfl
    | inr i =>
      cases i
      cases j with
      | inl j => rfl
      | inr j => cases j; rfl
  have hdet : N.det = 0 := by
    by_contra hne
    have hfull := Matrix.rank_of_det_ne_zero hne
    have hle := Matrix.rank_submatrix_le M f g
    change N.rank ≤ M.rank at hle
    simp only [Fintype.card_sum, Fintype.card_unit] at hfull
    omega
  rw [hblock, Matrix.det_fromBlocks_one₁₁, Matrix.det_unique] at hdet
  simp only [Matrix.sub_apply, Matrix.mul_apply] at hdet
  change M u v - ∑ i : κ, M u (c i) * M (r i) v = 0 at hdet
  exact sub_eq_zero.mp hdet


end P07Pivot

namespace P07FourForm.Gram.Radical

private def ar : Fin 6 → Pair :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
    ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩]
private def ac : Fin 6 → Pair :=
  ![⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 2}, by decide⟩,
    ⟨{0, 3}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 1}, by decide⟩]
private def br : Fin 4 → Pair := ![ab 0 0, ab 0 1, ab 1 0, ab 1 1]
private def bc : Fin 4 → Pair := ![ab 1 1, ab 1 0, ab 0 1, ab 0 0]
private def r : Fin 6 ⊕ Fin 4 → Pair := Sum.elim ar br
private def c : Fin 6 ⊕ Fin 4 → Pair := Sum.elim ac bc

private theorem mixed_aa_zero
    (g : Finset (Fin 8) → ZMod 2)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (a b : Fin 4) (i : Fin 6) : pairing g (ab a b) (ac i) = 0 := by
  have shape : ∀ a b : Fin 4, ∀ i : Fin 6,
      let x := (ab a b).1
      let y := (ac i).1
      ¬Disjoint x y ∨
        (Disjoint x y ∧ (x ∪ y).card = 4 ∧
          ((x ∪ y) ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3) := by decide
  rcases shape a b i with hn | ⟨hd, hc, hcount⟩
  · simp [pairing, hn]
  · simp only [pairing, hd, ↓reduceIte]
    exact h3 _ hc hcount

/-- With pairing rank at most ten, every mixed-pair row lies in the span of
    the two rows with the same A index and B indices zero and one. -/
theorem mixed_rows_factor
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (hrank : (pairing g).rank ≤ 10) :
    ∀ (a k : Fin 4) (p : Pair),
      pairing g (ab a k) p =
        (coordinates g 0 k) 0 * pairing g (ab a 0) p +
        (coordinates g 0 k) 1 * pairing g (ab a 1) p := by
  classical
  have shape : ∀ i j : Fin 6 ⊕ Fin 4,
      let x := (r i).1
      let y := (c j).1
      if i = j then
        Disjoint x y ∧ (x ∪ y = {0, 1, 2, 3} ∨ x ∪ y = {0, 1, 4, 5})
      else
        ¬Disjoint x y ∨
          (Disjoint x y ∧ (x ∪ y).card = 4 ∧
            ((x ∪ y) ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3) := by decide
  have hminor : (pairing g).submatrix r c =
      (1 : Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) (ZMod 2)) := by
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
  have hAB' : ∀ s : Finset (Fin 8), s = {0, 1, 4, 5} → g s = 1 := by
    intro s hs
    simpa only [hs] using hAB
  have hb0 : coordinates g 0 0 = ![1, 0, 0, 0] := by
    funext i
    fin_cases i <;> simp [coordinates, ab, pairing] <;> apply hAB' <;> decide
  have hb1 : coordinates g 0 1 = ![0, 1, 0, 0] := by
    funext i
    fin_cases i <;> simp [coordinates, ab, pairing] <;> apply hAB' <;> decide
  intro a k p
  have hk := P07RankTenMixedGridFactors g hA hAB h3 hrank a k
  have h0 := P07RankTenMixedGridFactors g hA hAB h3 hrank a 0
  have h1 := P07RankTenMixedGridFactors g hA hAB h3 hrank a 1
  have hlin : coordinates g a k =
      (coordinates g 0 k) 0 • coordinates g a 0 +
      (coordinates g 0 k) 1 • coordinates g a 1 := by
    rw [hk, h0, h1]
    funext i
    fin_cases i <;>
      simp [hb0, hb1, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_comm]
  have hcol (i : Fin 6 ⊕ Fin 4) :
      pairing g (ab a k) (c i) =
        (coordinates g 0 k) 0 * pairing g (ab a 0) (c i) +
        (coordinates g 0 k) 1 * pairing g (ab a 1) (c i) := by
    cases i with
    | inl i =>
      simp only [c, Sum.elim_inl]
      rw [mixed_aa_zero g h3 a k i, mixed_aa_zero g h3 a 0 i,
        mixed_aa_zero g h3 a 1 i]
      simp
    | inr i =>
      have h := congrFun hlin i
      fin_cases i <;>
        simpa [c, bc, coordinates, Pi.smul_apply, Pi.add_apply, smul_eq_mul] using h
  have hrank' : (pairing g).rank ≤ Fintype.card (Fin 6 ⊕ Fin 4) := by simpa using hrank
  have hk' := P07Pivot.factor_of_identity_minor (pairing g) r c hminor hrank' (ab a k) p
  have h0' := P07Pivot.factor_of_identity_minor (pairing g) r c hminor hrank' (ab a 0) p
  have h1' := P07Pivot.factor_of_identity_minor (pairing g) r c hminor hrank' (ab a 1) p
  rw [hk', h0', h1', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hcol i]
  ring


end P07FourForm.Gram.Radical

theorem solution (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (hrank : (P07FourForm.pairing g).rank ≤ 10) :
    ∀ (a k : Fin 4) (p : P07FourForm.Pair),
      P07FourForm.pairing g (P07FourForm.Gram.ab a k) p =
        (P07FourForm.Gram.coordinates g 0 k) 0 *
          P07FourForm.pairing g (P07FourForm.Gram.ab a 0) p +
        (P07FourForm.Gram.coordinates g 0 k) 1 *
          P07FourForm.pairing g (P07FourForm.Gram.ab a 1) p :=
  P07FourForm.Gram.Radical.mixed_rows_factor g hA hAB h3 hrank

#print axioms solution
