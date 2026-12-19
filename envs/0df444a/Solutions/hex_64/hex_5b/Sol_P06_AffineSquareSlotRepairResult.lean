-- Prove2me | solution 1 for P06_AffineSquareSlotRepairResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T13:43:36.009364+00:00
-- url     : https://prove2.me/submissions/51773ea5-8243-4ccf-ac33-821a82377f4c

import Definitions.hex_9a.hex_de.Def_P06_AffineSquareSlotRepairDefinition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

noncomputable section

namespace AffineSquareSlotRepairProof

open P06AffineSquareRepair

variable {R : Type} [CommRing R] [Nontrivial R]

theorem add_self_zero {σ : Type} (hchar : ∀ a : R, a + a = 0)
    (p : MvPolynomial σ R) : p + p = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [← MvPolynomial.C_add, hchar a]
      simp
  | add p q hp hq =>
      calc
        (p + q) + (p + q) = (p + p) + (q + q) := by ac_rfl
        _ = 0 := by rw [hp, hq]; simp
  | mul_X p i hp =>
      rw [← add_mul, hp, zero_mul]

theorem add_square_charTwo {σ : Type} (hchar : ∀ a : R, a + a = 0)
    (a b : MvPolynomial σ R) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have hring : (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
  rw [hring, add_self_zero hchar (a * b)]
  simp

theorem sum_square_charTwo {ι : Type} (hchar : ∀ a : R, a + a = 0)
    (s : Finset ι) (f : ι → MvPolynomial ι R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_square_charTwo hchar]
      rw [ih]

theorem squareFactorReplacement_specializes {n : Nat}
    (hchar : ∀ a : R, a + a = 0) (c : Fin n → R) :
    booleanSlotEval (squareFactorReplacement c) = linearSquareSource c := by
  classical
  unfold booleanSlotEval squareFactorReplacement linearSquareSource baseVar slotVar
  rw [MvPolynomial.eval₂_sum]
  have hsum := sum_square_charTwo hchar (Finset.univ : Finset (Fin n))
    (fun j : Fin n => MvPolynomial.C (c j) * MvPolynomial.X j)
  rw [hsum]
  apply Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n)))
    (s₂ := Finset.univ) rfl
  intro i hi
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_X]
  let x : MvPolynomial (Fin n) R := MvPolynomial.X (i : Fin n)
  have hslot : x + (x ^ 2 + x) = x ^ 2 := by
    calc
      x + (x ^ 2 + x) = x ^ 2 + (x + x) := by ac_rfl
      _ = x ^ 2 := by rw [add_self_zero hchar x]; simp
  rw [hslot]
  simp [map_pow]
  ring

theorem originalSquareFactor_specializes {n : Nat}
    (hchar : ∀ a : R, a + a = 0) (c : Fin n → R) :
    booleanSlotEval (originalSquareFactor c) = linearSquareSource c := by
  classical
  unfold booleanSlotEval originalSquareFactor linearSquareSource baseVar
  rw [MvPolynomial.eval₂_sum]
  have hsum := sum_square_charTwo hchar (Finset.univ : Finset (Fin n))
    (fun j : Fin n => MvPolynomial.C (c j) * MvPolynomial.X j)
  rw [hsum]
  apply Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n)))
    (s₂ := Finset.univ) rfl
  intro i hi
  simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
    map_pow]
  ring

theorem externalSlotFactor_zeroSlots {n : Nat} (d : Fin n → R) :
    zeroSlotEval (externalSlotFactor d) = 0 := by
  classical
  unfold zeroSlotEval externalSlotFactor slotVar
  rw [MvPolynomial.eval₂_sum]
  simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]

theorem eval_bool_mul {n : Nat} (p q : SlotPoly R n) :
    booleanSlotEval (p * q) = booleanSlotEval p * booleanSlotEval q := by
  unfold booleanSlotEval
  exact MvPolynomial.eval₂_mul _ _

theorem eval_zero_mul {n : Nat} (p q : SlotPoly R n) :
    zeroSlotEval (p * q) = zeroSlotEval p * zeroSlotEval q := by
  unfold zeroSlotEval
  exact MvPolynomial.eval₂_mul _ _

theorem repairedSquareTerm_zeroSlots {n : Nat} (outer : SlotPoly R n)
    (d c : Fin n → R) : zeroSlotEval (repairedSquareTerm outer d c) = 0 := by
  unfold repairedSquareTerm
  rw [eval_zero_mul, eval_zero_mul, externalSlotFactor_zeroSlots d]
  simp

theorem repairedSquareTerm_matches_original {n : Nat}
    (hchar : ∀ a : R, a + a = 0) (outer : SlotPoly R n)
    (d c : Fin n → R) :
    booleanSlotEval (repairedSquareTerm outer d c) =
      booleanSlotEval (originalSquareTerm outer d c) := by
  calc
    booleanSlotEval (repairedSquareTerm outer d c) =
        booleanSlotEval (externalSlotFactor d) * booleanSlotEval outer *
          linearSquareSource c := by
      unfold repairedSquareTerm
      rw [eval_bool_mul, eval_bool_mul,
        squareFactorReplacement_specializes hchar c]
    _ = booleanSlotEval (originalSquareTerm outer d c) := by
      change booleanSlotEval (externalSlotFactor d) * booleanSlotEval outer *
          linearSquareSource c =
        booleanSlotEval (externalSlotFactor d * outer * originalSquareFactor c)
      rw [eval_bool_mul, eval_bool_mul, originalSquareFactor_specializes hchar c]

lemma linearTotalDegree_le_one {n : Nat} (d : Fin n → R)
    (i : Fin n → MvPolynomial (Fin n ⊕ Fin n) R) (hi : ∀ j, (i j).totalDegree ≤ 1) :
    (∑ j ∈ Finset.univ, MvPolynomial.C (d j) * i j).totalDegree ≤ 1 := by
  classical
  calc
    (∑ j ∈ Finset.univ, MvPolynomial.C (d j) * i j).totalDegree ≤
        (Finset.univ.sup fun j : Fin n =>
          (MvPolynomial.C (d j) * i j).totalDegree) :=
      MvPolynomial.totalDegree_finsetSum _ _
    _ ≤ 1 := Finset.sup_le fun j hj => by
      have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (d j)) (i j)
      simpa [MvPolynomial.totalDegree_C] using le_trans hmul (by simpa using hi j)

theorem externalSlotFactor_degree_le_one {n : Nat} (d : Fin n → R) :
    (externalSlotFactor d).totalDegree ≤ 1 := by
  apply linearTotalDegree_le_one d slotVar
  intro j
  simp [slotVar, MvPolynomial.totalDegree_X]

theorem squareFactorReplacement_degree_le_one {n : Nat} (c : Fin n → R) :
    (squareFactorReplacement c).totalDegree ≤ 1 := by
  classical
  calc
    (squareFactorReplacement c).totalDegree ≤
        (Finset.univ.sup fun i : Fin n =>
          (MvPolynomial.C (c i ^ 2) * (baseVar i + slotVar i)).totalDegree) := by
            unfold squareFactorReplacement
            exact MvPolynomial.totalDegree_finsetSum _ _
    _ ≤ 1 := Finset.sup_le fun i hi => by
      have hsum := MvPolynomial.totalDegree_add (baseVar (R := R) i) (slotVar (R := R) i)
      have hvars : (baseVar (R := R) i + slotVar (R := R) i).totalDegree ≤ 1 := by
        calc
          (baseVar (R := R) i + slotVar (R := R) i).totalDegree ≤
              max (baseVar (R := R) i).totalDegree (slotVar (R := R) i).totalDegree := hsum
          _ ≤ 1 := by simp [baseVar, slotVar, MvPolynomial.totalDegree_X]
      have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (c i ^ 2))
        (baseVar (R := R) i + slotVar (R := R) i)
      have hC : (MvPolynomial.C (c i ^ 2) : MvPolynomial (Fin n ⊕ Fin n) R).totalDegree = 0 := by
        rw [map_pow]
        have hp : ((MvPolynomial.C (c i) : MvPolynomial (Fin n ⊕ Fin n) R) ^ 2).totalDegree ≤ 0 := by
          calc
            ((MvPolynomial.C (c i) : MvPolynomial (Fin n ⊕ Fin n) R) ^ 2).totalDegree ≤
                2 * (MvPolynomial.C (c i) : MvPolynomial (Fin n ⊕ Fin n) R).totalDegree :=
              MvPolynomial.totalDegree_pow _ _
            _ = 0 := by simp
        exact Nat.eq_zero_of_le_zero hp
      calc
        (MvPolynomial.C (c i ^ 2) *
            (baseVar (R := R) i + slotVar (R := R) i)).totalDegree ≤
            (MvPolynomial.C (c i ^ 2)).totalDegree +
              (baseVar (R := R) i + slotVar (R := R) i).totalDegree := hmul
        _ ≤ 0 + 1 := by rw [hC]; exact add_le_add_right hvars 0
        _ = 1 := by simp

theorem repairedSquareTerm_degree_bound {n m : Nat}
    (outer : SlotPoly R n) (d c : Fin n → R)
    (houter : outer.totalDegree + 2 ≤ m) :
    (repairedSquareTerm outer d c).totalDegree ≤ m := by
  have hext := externalSlotFactor_degree_le_one d
  have hrep := squareFactorReplacement_degree_le_one c
  have hmul₁ := MvPolynomial.totalDegree_mul (externalSlotFactor d) outer
  have hmul₂ := MvPolynomial.totalDegree_mul
    (externalSlotFactor d * outer) (squareFactorReplacement c)
  unfold repairedSquareTerm
  omega

end AffineSquareSlotRepairProof

/-- The replacement theorem for arbitrary finite coefficient vectors and outer
factor over a nontrivial characteristic-two commutative ring. -/
theorem solution {R : Type} [CommRing R] [Nontrivial R] {n m : Nat}
    (hchar : ∀ a : R, a + a = 0) (outer : P06AffineSquareRepair.SlotPoly R n)
    (d c : Fin n → R) :
    P06_AffineSquareSlotRepairDefinition R n m hchar outer d c := by
  refine ⟨?_, ?_, ?_⟩
  · exact AffineSquareSlotRepairProof.repairedSquareTerm_matches_original hchar outer d c
  · exact AffineSquareSlotRepairProof.repairedSquareTerm_zeroSlots outer d c
  · exact AffineSquareSlotRepairProof.repairedSquareTerm_degree_bound outer d c

namespace P06AffineSquareRepairExamples

open P06AffineSquareRepair

example {R : Type} [CommRing R] [Nontrivial R]
    (hchar : ∀ a : R, a + a = 0) (L : MvPolynomial (Fin 1) R) : L + L = 0 := by
  exact AffineSquareSlotRepairProof.add_self_zero hchar L

example {R : Type} [CommRing R] [Nontrivial R]
    (hchar : ∀ a : R, a + a = 0) :
    let c : Fin 2 → R := fun _ => 1
    let d : Fin 2 → R := fun _ => 1
    let outer : SlotPoly R 2 := 1
    P06_AffineSquareSlotRepairDefinition R 2 2 hchar outer d c := by
  dsimp
  exact solution hchar _ _ _

end P06AffineSquareRepairExamples

#print axioms solution
#print axioms AffineSquareSlotRepairProof.repairedSquareTerm_matches_original
#print axioms AffineSquareSlotRepairProof.repairedSquareTerm_zeroSlots
#print axioms AffineSquareSlotRepairProof.repairedSquareTerm_degree_bound
