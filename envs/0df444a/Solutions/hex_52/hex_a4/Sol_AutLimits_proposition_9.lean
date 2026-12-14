-- Prove2me | solution 1 for AutLimits.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:23:50.352931+00:00
-- url     : https://prove2.me/submissions/e79a3feb-cfaa-4722-88e1-0df5d7f31a25

import Mathlib
import Definitions.hex_a7.hex_b9.Def_AutLimits_Gates

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

namespace P2M_52a4335e

def idx : Fin 3 ⊕ Fin 3 → ℕ
  | Sum.inl i => i
  | Sum.inr i => 3 + i

def decB (L : List ℕ) : BMat (Fin 3) :=
  Matrix.of fun p q => if (L.getD (idx p) 0).testBit (idx q) then 1 else 0

def rx (r : ℕ) (B : List ℕ) : ℕ :=
  (if r.testBit 0 then B.getD 0 0 else 0) ^^^ (if r.testBit 1 then B.getD 1 0 else 0) ^^^
  (if r.testBit 2 then B.getD 2 0 else 0) ^^^ (if r.testBit 3 then B.getD 3 0 else 0) ^^^
  (if r.testBit 4 then B.getD 4 0 else 0) ^^^ (if r.testBit 5 then B.getD 5 0 else 0)

def mulc (A B : List ℕ) : List ℕ := A.map (fun r => rx r B)

lemma b2z_xor (x y : Bool) :
    (if (x ^^ y) = true then (1 : ZMod 2) else 0) =
      (if x = true then 1 else 0) + (if y = true then 1 else 0) := by
  cases x <;> cases y <;> decide

lemma b2z_and (x y : Bool) :
    (if (x && y) = true then (1 : ZMod 2) else 0) =
      (if x = true then 1 else 0) * (if y = true then 1 else 0) := by
  cases x <;> cases y <;> decide

lemma testBit_ite (c : Bool) (x j : ℕ) :
    (if c = true then x else 0).testBit j = (c && x.testBit j) := by
  cases c <;> simp

lemma decB_mulc (A B : List ℕ) : decB (mulc A B) = decB A * decB B := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
  have h0 : rx 0 B = 0 := by simp [rx]
  have hg : (mulc A B).getD (idx p) 0 = rx (A.getD (idx p) 0) B := by
    unfold mulc
    conv_lhs => rw [← h0]
    rw [List.getD_map]
  have i0 : idx (Sum.inl 0) = 0 := rfl
  have i1 : idx (Sum.inl 1) = 1 := rfl
  have i2 : idx (Sum.inl 2) = 2 := rfl
  have i3 : idx (Sum.inr 0) = 3 := rfl
  have i4 : idx (Sum.inr 1) = 4 := rfl
  have i5 : idx (Sum.inr 2) = 5 := rfl
  simp only [decB, Matrix.of_apply]
  rw [hg]
  simp only [rx, Nat.testBit_xor, testBit_ite, b2z_xor, b2z_and, i0, i1, i2, i3, i4, i5]
  ring

def IDc : List ℕ := [1, 2, 4, 8, 16, 32]

lemma decB_IDc : decB IDc = 1 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;> rfl

def CZc : List ℕ := [1, 2, 4, 10, 17, 32]
def S2c : List ℕ := [1, 2, 4, 8, 16, 36]
def H0c : List ℕ := [8, 2, 4, 1, 16, 32]
def CX12c : List ℕ := [1, 2, 6, 8, 48, 32]
def CX01c : List ℕ := [1, 3, 4, 24, 16, 32]
def CX21c : List ℕ := [1, 6, 4, 8, 16, 48]

lemma decB_CZc : decB CZc = czMat 0 1 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;> rfl

lemma decB_S2c : decB S2c = sMat 2 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;> rfl

lemma decB_H0c : decB H0c = hMat 0 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;> rfl

lemma decB_CX12c : decB CX12c = cxMat 1 2 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;> rfl

lemma decB_CX01c : decB CX01c = cxMat 0 1 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;> rfl

lemma decB_CX21c : decB CX21c = cxMat 2 1 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;> rfl


def K1 : List ℕ := [1, 52, 22, 9, 48, 6]

def K2 : List ℕ := [1, 54, 19, 57, 51, 21]

def Ac : List ℕ := [1, 2, 4, 10, 17, 36]

def Bc : List ℕ := [24, 7, 3, 1, 32, 48]

def Hset : List (List ℕ) := [[1, 2, 4, 8, 16, 32],
  [1, 52, 22, 9, 48, 6],
  [1, 54, 19, 57, 51, 21],
  [1, 32, 18, 8, 54, 34],
  [1, 53, 22, 56, 38, 37],
  [1, 20, 5, 62, 3, 39],
  [1, 3, 4, 30, 17, 33],
  [1, 6, 4, 9, 20, 50],
  [1, 21, 5, 57, 3, 35],
  [1, 33, 18, 63, 36, 17],
  [1, 52, 22, 31, 48, 7],
  [1, 38, 23, 29, 53, 37],
  [1, 32, 18, 58, 55, 49],
  [1, 53, 22, 27, 49, 7],
  [1, 55, 19, 47, 50, 20],
  [1, 34, 22, 8, 38, 2],
  [1, 37, 19, 56, 32, 16],
  [1, 39, 23, 62, 53, 51],
  [1, 33, 18, 30, 55, 34],
  [1, 7, 4, 28, 16, 49],
  [1, 20, 5, 59, 6, 50],
  [1, 32, 18, 26, 54, 35],
  [1, 53, 22, 46, 38, 36],
  [1, 36, 19, 46, 33, 17],
  [1, 48, 23, 24, 52, 7],
  [1, 6, 4, 11, 21, 55],
  [1, 21, 5, 41, 2, 39],
  [1, 33, 18, 12, 55, 35],
  [1, 52, 22, 61, 39, 36],
  [1, 21, 5, 44, 2, 38],
  [1, 50, 18, 9, 36, 52],
  [1, 35, 22, 57, 48, 54],
  [1, 17, 5, 63, 6, 48],
  [1, 7, 4, 31, 21, 51],
  [1, 37, 19, 29, 33, 3],
  [1, 49, 23, 58, 52, 17],
  [1, 7, 4, 27, 21, 50],
  [1, 20, 5, 47, 2, 35],
  [1, 35, 22, 47, 48, 55],
  [1, 36, 19, 25, 51, 39],
  [1, 38, 23, 10, 34, 2],
  [1, 32, 18, 40, 37, 16],
  [1, 6, 4, 13, 20, 51],
  [1, 21, 5, 60, 3, 34],
  [1, 33, 18, 45, 36, 16],
  [1, 16, 5, 45, 7, 49],
  [1, 54, 19, 57, 32, 35],
  [1, 38, 23, 10, 53, 36],
  [1, 34, 22, 60, 39, 21],
  [1, 37, 19, 14, 33, 2],
  [1, 39, 23, 14, 52, 37],
  [1, 33, 18, 45, 54, 49],
  [1, 20, 5, 42, 2, 34],
  [1, 53, 22, 13, 49, 6],
  [1, 39, 23, 25, 52, 36],
  [1, 33, 18, 63, 54, 48],
  [1, 16, 5, 56, 6, 53],
  [1, 51, 18, 62, 54, 20],
  [1, 34, 22, 30, 38, 3],
  [1, 49, 23, 28, 34, 54],
  [1, 50, 18, 59, 37, 38],
  [1, 35, 22, 26, 39, 3],
  [1, 17, 5, 46, 7, 53],
  [1, 7, 4, 24, 20, 55],
  [1, 55, 19, 11, 32, 49],
  [1, 39, 23, 41, 53, 50],
  [1, 35, 22, 12, 39, 2],
  [1, 36, 19, 61, 33, 16],
  [1, 38, 23, 44, 52, 51],
  [1, 51, 18, 44, 54, 21],
  [1, 16, 5, 56, 3, 37],
  [1, 6, 4, 11, 17, 49],
  [1, 36, 19, 61, 50, 52],
  [1, 48, 23, 15, 35, 54],
  [1, 6, 4, 15, 17, 48],
  [1, 21, 5, 44, 7, 51],
  [1, 37, 19, 43, 32, 17],
  [1, 7, 4, 24, 16, 48],
  [1, 20, 5, 62, 6, 51],
  [1, 48, 23, 24, 35, 55],
  [1, 51, 18, 62, 36, 39],
  [1, 3, 4, 30, 21, 34],
  [1, 48, 23, 15, 52, 6],
  [1, 50, 18, 41, 37, 39],
  [1, 35, 22, 12, 49, 33],
  [1, 17, 5, 43, 7, 52],
  [1, 7, 4, 28, 20, 54],
  [1, 49, 23, 28, 53, 7],
  [1, 38, 23, 59, 52, 50],
  [1, 52, 22, 43, 39, 37],
  [1, 49, 23, 11, 53, 6],
  [1, 20, 5, 59, 3, 38],
  [1, 48, 23, 63, 34, 33],
  [1, 51, 18, 31, 37, 52],
  [1, 3, 4, 29, 20, 38],
  [1, 17, 5, 58, 3, 32],
  [1, 50, 18, 27, 36, 53],
  [1, 39, 23, 25, 35, 3],
  [1, 2, 4, 10, 17, 36],
  [1, 16, 5, 40, 7, 48],
  [1, 51, 18, 13, 37, 53],
  [1, 34, 22, 60, 49, 55],
  [1, 49, 23, 45, 35, 33],
  [1, 35, 22, 57, 38, 21],
  [1, 36, 19, 10, 32, 2],
  [1, 21, 5, 60, 6, 55],
  [1, 2, 4, 14, 21, 39],
  [1, 49, 23, 45, 52, 16],
  [1, 34, 22, 42, 49, 54],
  [1, 36, 19, 25, 32, 3],
  [1, 48, 23, 63, 53, 17],
  [1, 3, 4, 25, 20, 39],
  [1, 17, 5, 63, 3, 33],
  [1, 51, 18, 31, 55, 7],
  [1, 37, 19, 14, 50, 39],
  [1, 16, 5, 40, 2, 32],
  [1, 6, 4, 13, 16, 53],
  [1, 54, 19, 42, 51, 20],
  [1, 38, 23, 29, 34, 3],
  [1, 37, 19, 29, 50, 38],
  [1, 17, 5, 58, 6, 49],
  [1, 36, 19, 10, 51, 38],
  [1, 32, 18, 58, 37, 17],
  [1, 3, 4, 29, 16, 37],
  [1, 53, 22, 27, 39, 50],
  [1, 55, 19, 47, 33, 35],
  [1, 54, 19, 42, 32, 34],
  [1, 2, 4, 14, 17, 37],
  [1, 34, 22, 42, 39, 20],
  [1, 49, 23, 58, 35, 32],
  [1, 35, 22, 47, 38, 20],
  [1, 48, 23, 40, 53, 16],
  [1, 55, 19, 60, 33, 34],
  [1, 32, 18, 40, 55, 48],
  [1, 54, 19, 28, 50, 7],
  [1, 38, 23, 59, 35, 20],
  [1, 3, 4, 26, 17, 32],
  [1, 55, 19, 24, 32, 48],
  [1, 50, 18, 41, 55, 21],
  [1, 2, 4, 12, 16, 33],
  [1, 16, 5, 61, 6, 52],
  [1, 37, 19, 56, 51, 53],
  [1, 49, 23, 11, 34, 55],
  [1, 52, 22, 61, 49, 16],
  [1, 54, 19, 15, 50, 6],
  [1, 51, 18, 44, 36, 38],
  [1, 55, 19, 24, 51, 7],
  [1, 39, 23, 62, 34, 20],
  [1, 34, 22, 30, 48, 33],
  [1, 6, 4, 15, 21, 54],
  [1, 39, 23, 41, 34, 21],
  [1, 33, 18, 12, 37, 2],
  [1, 54, 19, 28, 33, 49],
  [1, 50, 18, 59, 55, 20],
  [1, 3, 4, 26, 21, 35],
  [1, 17, 5, 46, 2, 36],
  [1, 17, 5, 43, 2, 37],
  [1, 37, 19, 43, 51, 52],
  [1, 36, 19, 46, 50, 53],
  [1, 16, 5, 61, 3, 36],
  [1, 21, 5, 41, 7, 50],
  [1, 53, 22, 46, 48, 17],
  [1, 2, 4, 8, 20, 34],
  [1, 52, 22, 43, 49, 17],
  [1, 35, 22, 26, 49, 32],
  [1, 55, 19, 11, 51, 6],
  [1, 34, 22, 8, 48, 32],
  [1, 54, 19, 15, 33, 48],
  [1, 2, 4, 12, 20, 35],
  [1, 3, 4, 25, 16, 36],
  [1, 48, 23, 40, 34, 32],
  [1, 55, 19, 60, 50, 21],
  [1, 21, 5, 57, 6, 54],
  [1, 2, 4, 10, 21, 38],
  [1, 16, 5, 45, 2, 33],
  [1, 7, 4, 31, 17, 52],
  [1, 39, 23, 14, 35, 2],
  [1, 53, 22, 13, 39, 51],
  [1, 50, 18, 27, 54, 7],
  [1, 20, 5, 42, 7, 54],
  [1, 20, 5, 47, 7, 55],
  [1, 50, 18, 9, 54, 6],
  [1, 7, 4, 27, 17, 53],
  [1, 6, 4, 9, 16, 52],
  [1, 51, 18, 13, 55, 6],
  [1, 52, 22, 9, 38, 50],
  [1, 52, 22, 31, 38, 51],
  [1, 53, 22, 56, 48, 16],
  [1, 38, 23, 44, 35, 21],
  [1, 33, 18, 30, 37, 3],
  [1, 32, 18, 26, 36, 3],
  [1, 32, 18, 8, 36, 2]]

def Recs : List (List ℕ × List Bool × List ℕ × List Bool × List ℕ) := [([1, 2, 4, 8, 16, 32], [true, true, true, false, true, false, true], [1, 2, 4, 8, 16, 32], [], [24, 7, 3, 1, 32, 48]),
  ([32, 1, 18, 54, 26, 35], [], [36, 1, 19, 51, 25, 39], [true, true, true, true, false, true, true, false, true], [48, 49, 23, 45, 63, 54]),
  ([16, 8, 60, 42, 13, 20], [], [17, 10, 59, 44, 15, 21], [], [32, 1, 18, 54, 26, 35]),
  ([48, 49, 23, 45, 63, 54], [], [53, 52, 22, 43, 56, 51], [], [16, 8, 60, 42, 13, 20]),
  ([8, 12, 6, 49, 48, 16], [], [10, 14, 6, 52, 53, 17], [], [1, 2, 4, 8, 16, 32]),
  ([40, 34, 61, 33, 16, 32], [], [46, 38, 58, 37, 17, 36], [], [49, 55, 10, 40, 32, 48]),
  ([24, 7, 3, 1, 32, 48], [], [27, 7, 3, 1, 36, 53], [], [33, 28, 31, 24, 48, 16]),
  ([56, 59, 27, 9, 13, 29], [], [63, 60, 24, 11, 15, 30], [true, false, true, true, true], [17, 10, 59, 44, 15, 21]),
  ([4, 27, 3, 63, 30, 17], [true, false, false, true, true], [4, 27, 3, 63, 30, 17], [], [3, 62, 31, 13, 37, 56]),
  ([36, 1, 19, 51, 25, 39], [], [32, 1, 18, 54, 26, 35], [true, true, false, true, true, true, true, false], [51, 32, 18, 26, 62, 25]),
  ([20, 38, 58, 37, 13, 29], [], [21, 34, 61, 33, 15, 30], [], [35, 52, 22, 43, 26, 58]),
  ([52, 50, 8, 46, 36, 53], [], [49, 55, 10, 40, 32, 48], [], [19, 23, 1, 53, 51, 11]),
  ([12, 14, 6, 52, 61, 45], [], [14, 12, 6, 49, 58, 43], [], [2, 5, 4, 19, 10, 42]),
  ([44, 23, 49, 11, 26, 15], [], [42, 22, 52, 9, 25, 13], [], [50, 60, 8, 30, 38, 29]),
  ([28, 62, 31, 13, 4, 20], [true, false, true, false, true], [31, 21, 61, 26, 43, 17], [true, true, true, true, false, false], [34, 1, 22, 39, 42, 20]),
  ([60, 50, 8, 46, 30, 33], [], [59, 55, 10, 40, 29, 37], [], [18, 23, 1, 53, 37, 40]),
  ([2, 5, 4, 19, 10, 42], [false, true, false, true, true, true, true], [2, 5, 4, 19, 10, 42], [], [7, 27, 3, 63, 6, 54]),
  ([34, 1, 22, 39, 42, 20], [], [38, 1, 23, 35, 44, 21], [false, true, false, false, true], [55, 59, 10, 29, 34, 30]),
  ([18, 23, 1, 53, 37, 40], [true, true, false, true, true, false, false, false], [19, 23, 1, 53, 51, 11], [true, true, true, false, true, true, false, false, false], [39, 49, 23, 45, 25, 61]),
  ([50, 60, 8, 30, 38, 29], [], [55, 59, 10, 29, 34, 30], [], [23, 18, 1, 37, 52, 58]),
  ([10, 14, 6, 52, 53, 17], [], [8, 12, 6, 49, 48, 16], [], [6, 5, 4, 19, 11, 56]),
  ([42, 22, 52, 9, 25, 13], [], [44, 23, 49, 11, 26, 15], [], [54, 36, 19, 25, 57, 26]),
  ([26, 8, 50, 20, 39, 62], [], [25, 10, 55, 21, 35, 57], [], [38, 1, 23, 35, 44, 21]),
  ([58, 60, 8, 30, 18, 55], [], [61, 59, 10, 29, 19, 50], [], [22, 18, 1, 37, 39, 12]),
  ([6, 5, 4, 19, 11, 56], [true, true, false, true, false, true, false], [6, 5, 4, 19, 11, 56], [], [4, 27, 3, 63, 30, 17]),
  ([38, 1, 23, 35, 44, 21], [], [34, 1, 22, 39, 42, 20], [false, true, false, false], [52, 50, 8, 46, 36, 53]),
  ([22, 18, 1, 37, 39, 12], [true, false, true, false, false, true], [23, 18, 1, 37, 52, 58], [true, false, false, true], [36, 1, 19, 51, 25, 39]),
  ([54, 36, 19, 25, 57, 26], [], [51, 32, 18, 26, 62, 25], [false, true, false, true, false], [20, 38, 58, 37, 13, 29]),
  ([14, 12, 6, 49, 58, 43], [], [12, 14, 6, 52, 61, 45], [], [5, 2, 4, 8, 22, 46]),
  ([46, 38, 58, 37, 17, 36], [], [40, 34, 61, 33, 16, 32], [], [53, 52, 22, 43, 56, 51]),
  ([30, 22, 52, 9, 59, 38], [], [29, 23, 49, 11, 60, 34], [true, true, true, true, true, false, true], [37, 31, 28, 27, 53, 17]),
  ([62, 28, 31, 24, 51, 11], [], [57, 31, 28, 27, 54, 9], [], [21, 34, 61, 33, 15, 30]),
  ([33, 28, 31, 24, 48, 16], [], [37, 31, 28, 27, 53, 17], [], [40, 34, 61, 33, 16, 32]),
  ([17, 10, 59, 44, 15, 21], [], [16, 8, 60, 42, 13, 20], [true, true, false, true, true, false, false], [56, 59, 27, 9, 13, 29]),
  ([49, 55, 10, 40, 32, 48], [], [52, 50, 8, 46, 36, 53], [], [8, 12, 6, 49, 48, 16]),
  ([9, 61, 34, 62, 20, 25], [], [11, 58, 38, 57, 21, 26], [], [25, 10, 55, 21, 35, 57]),
  ([41, 18, 32, 40, 34, 23], [], [47, 19, 36, 46, 38, 22], [true, true, true, true, false, false, true], [41, 18, 32, 40, 34, 23]),
  ([25, 10, 55, 21, 35, 57], [], [26, 8, 50, 20, 39, 62], [false, true, false, true, false, true, true], [57, 31, 28, 27, 54, 9]),
  ([57, 31, 28, 27, 54, 9], [], [62, 28, 31, 24, 51, 11], [], [9, 61, 34, 62, 20, 25]),
  ([5, 2, 4, 8, 22, 46], [true, true, true, true, false, true, true, false, false], [5, 2, 4, 8, 22, 46], [], [27, 7, 3, 1, 36, 53]),
  ([37, 31, 28, 27, 53, 17], [], [33, 28, 31, 24, 48, 16], [], [43, 61, 34, 62, 11, 56]),
  ([21, 34, 61, 33, 15, 30], [], [20, 38, 58, 37, 13, 29], [], [59, 55, 10, 40, 29, 37]),
  ([53, 52, 22, 43, 56, 51], [], [48, 49, 23, 45, 63, 54], [false, false, true, true, false, true, false, true], [11, 58, 38, 57, 21, 26]),
  ([13, 18, 33, 30, 29, 37], [false, true, true, true, true, false], [15, 48, 39, 38, 21, 57], [true, true, true, true, false, false, true, false], [26, 8, 50, 20, 39, 62]),
  ([45, 58, 38, 57, 9, 63], [], [43, 61, 34, 62, 11, 56], [], [42, 22, 52, 9, 25, 13]),
  ([29, 23, 49, 11, 60, 34], [], [30, 22, 52, 9, 59, 38], [], [58, 60, 8, 30, 18, 55]),
  ([61, 59, 10, 29, 19, 50], [], [58, 60, 8, 30, 18, 55], [true, true, true, false, true, false, true], [10, 14, 6, 52, 53, 17]),
  ([3, 62, 31, 13, 37, 56], [true, true, false, true, false, true, true], [3, 62, 31, 13, 37, 56], [], [31, 21, 61, 26, 43, 17]),
  ([35, 52, 22, 43, 26, 58], [], [39, 49, 23, 45, 25, 61], [], [47, 19, 36, 46, 38, 22]),
  ([19, 23, 1, 53, 51, 11], [false, true, false, true], [18, 23, 1, 53, 37, 40], [], [63, 60, 24, 11, 15, 30]),
  ([51, 32, 18, 26, 62, 25], [], [54, 36, 19, 25, 57, 26], [], [15, 48, 39, 38, 21, 57]),
  ([11, 58, 38, 57, 21, 26], [], [9, 61, 34, 62, 20, 25], [], [30, 22, 52, 9, 59, 38]),
  ([43, 61, 34, 62, 11, 56], [], [45, 58, 38, 57, 9, 63], [true, false, false, false, true], [46, 38, 58, 37, 17, 36]),
  ([27, 7, 3, 1, 36, 53], [], [24, 7, 3, 1, 32, 48], [], [62, 28, 31, 24, 51, 11]),
  ([59, 55, 10, 40, 29, 37], [], [60, 50, 8, 46, 30, 33], [], [14, 12, 6, 49, 58, 43]),
  ([7, 27, 3, 63, 6, 54], [true, false, true, false, true, false, false, true, false], [7, 27, 3, 63, 6, 54], [], [28, 62, 31, 13, 4, 20]),
  ([39, 49, 23, 45, 25, 61], [], [35, 52, 22, 43, 26, 58], [false, false, true], [44, 23, 49, 11, 26, 15]),
  ([23, 18, 1, 37, 52, 58], [true, false, true, true, false, false], [22, 18, 1, 37, 39, 12], [true, true, false, true, true, true, true, false], [60, 50, 8, 46, 30, 33]),
  ([55, 59, 10, 29, 34, 30], [], [50, 60, 8, 30, 38, 29], [true, true, true, true, false, true, true, false, false], [12, 14, 6, 52, 61, 45]),
  ([15, 48, 39, 38, 21, 57], [false, true, false, false, true, false], [13, 18, 33, 30, 29, 37], [true, false, false, false, true, false, false, false], [29, 23, 49, 11, 60, 34]),
  ([47, 19, 36, 46, 38, 22], [], [41, 18, 32, 40, 34, 23], [true, false, false, false, true, false, false], [45, 58, 38, 57, 9, 63]),
  ([31, 21, 61, 26, 43, 17], [false, false, false, true, false, false, false], [28, 62, 31, 13, 4, 20], [true, true, true, false, true, false, true], [61, 59, 10, 29, 19, 50]),
  ([63, 60, 24, 11, 15, 30], [], [56, 59, 27, 9, 13, 29], [], [13, 18, 33, 30, 29, 37])]

def Kc (b : Bool) : List ℕ := if b then K1 else K2

def evalWord : List Bool → List ℕ
  | [] => IDc
  | b :: ws => mulc (Kc b) (evalWord ws)

def Tset : List (List ℕ) := Recs.map Prod.fst

lemma Hset_closed : ∀ w ∈ Hset, mulc w K1 ∈ Hset ∧ mulc w K2 ∈ Hset := by decide +kernel

lemma Recs_ok : ∀ r ∈ Recs, r.2.2.1 ∈ Tset ∧ mulc r.1 Ac = mulc (evalWord r.2.1) r.2.2.1 ∧
    r.2.2.2.2 ∈ Tset ∧ mulc r.1 Bc = mulc (evalWord r.2.2.2.1) r.2.2.2.2 := by decide +kernel

lemma IDc_mem_H : IDc ∈ Hset := by decide +kernel
lemma IDc_mem_T : IDc ∈ Tset := by decide +kernel
lemma Hset_len : Hset.length = 192 := by decide +kernel
lemma Tset_len : Tset.length = 63 := by decide +kernel


attribute [irreducible] Hset Recs Tset

lemma decB_Ac : decB Ac = czMat 0 1 * sMat 2 := by
  have h : Ac = mulc CZc S2c := by decide +kernel
  rw [h, decB_mulc, decB_CZc, decB_S2c]

lemma decB_Bc : decB Bc = hMat 0 * cxMat 1 2 * cxMat 0 1 * cxMat 2 1 := by
  have h : Bc = mulc (mulc (mulc H0c CX12c) CX01c) CX21c := by decide +kernel
  rw [h, decB_mulc, decB_mulc, decB_mulc, decB_H0c, decB_CX12c, decB_CX01c, decB_CX21c]

@[irreducible] def Yfin : Finset (BMat (Fin 3)) :=
  (Hset.toFinset ×ˢ Tset.toFinset).image (fun x => decB x.1 * decB x.2)

lemma mem_Yfin {X : BMat (Fin 3)} :
    X ∈ Yfin ↔ ∃ w ∈ Hset, ∃ c ∈ Tset, X = decB w * decB c := by
  simp only [Yfin, Finset.mem_image, Finset.mem_product, List.mem_toFinset, Prod.exists]
  constructor
  · rintro ⟨w, c, ⟨hw, hc⟩, rfl⟩
    exact ⟨w, hw, c, hc, rfl⟩
  · rintro ⟨w, hw, c, hc, rfl⟩
    exact ⟨w, c, ⟨hw, hc⟩, rfl⟩

lemma H_word (w : List ℕ) (hw : w ∈ Hset) (ws : List Bool) :
    ∃ w' ∈ Hset, decB w * decB (evalWord ws) = decB w' := by
  induction ws generalizing w with
  | nil => exact ⟨w, hw, by rw [evalWord, decB_IDc, Matrix.mul_one]⟩
  | cons b ws ih =>
    have hw1 : mulc w (Kc b) ∈ Hset := by
      cases b
      · exact (Hset_closed w hw).2
      · exact (Hset_closed w hw).1
    obtain ⟨w', hw', h⟩ := ih _ hw1
    refine ⟨w', hw', ?_⟩
    rw [evalWord, decB_mulc, ← Matrix.mul_assoc, ← decB_mulc, h]

lemma Y_mul_gen (X : BMat (Fin 3)) (hX : X ∈ Yfin) (g : BMat (Fin 3))
    (hg : g = decB Ac ∨ g = decB Bc) : X * g ∈ Yfin := by
  rw [mem_Yfin] at hX ⊢
  obtain ⟨w, hw, c, hc, rfl⟩ := hX
  unfold Tset at hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, h2, h3, h4⟩ := Recs_ok r hr
  rcases hg with rfl | rfl
  · obtain ⟨w', hw', hw'eq⟩ := H_word w hw r.2.1
    refine ⟨w', hw', r.2.2.1, h1, ?_⟩
    rw [Matrix.mul_assoc, ← decB_mulc, h2, decB_mulc, ← Matrix.mul_assoc, hw'eq]
  · obtain ⟨w', hw', hw'eq⟩ := H_word w hw r.2.2.2.1
    refine ⟨w', hw', r.2.2.2.2, h3, ?_⟩
    rw [Matrix.mul_assoc, ← decB_mulc, h4, decB_mulc, ← Matrix.mul_assoc, hw'eq]

lemma G2_sub (M : Sp (Fin 3)) (hM : M ∈ G2two) : toBMat M ∈ Yfin := by
  have key : ∀ X ∈ Yfin, X * toBMat M ∈ Yfin := by
    unfold G2two genBy at hM
    induction hM using Subgroup.closure_induction with
    | mem g hg =>
      intro X hX
      apply Y_mul_gen X hX
      rcases hg with h | h
      · left
        rw [h, decB_Ac]
      · right
        rw [h, decB_Bc]
    | one =>
      intro X hX
      simpa using hX
    | mul x y _ _ hx hy =>
      intro X hX
      show X * (toBMat x * toBMat y) ∈ Yfin
      rw [← Matrix.mul_assoc]
      exact hy _ (hx X hX)
    | inv x _ hx =>
      intro X hX
      have hfin : (↑Yfin : Set (BMat (Fin 3))).Finite := Yfin.finite_toSet
      have hmaps : Set.MapsTo (fun Z => Z * toBMat x) (↑Yfin : Set (BMat (Fin 3))) ↑Yfin :=
        fun Z hZ => hx Z hZ
      have hxinv : toBMat x * toBMat x⁻¹ = 1 := by
        show ((x * x⁻¹ : Sp (Fin 3)) : BMat (Fin 3)) = 1
        rw [mul_inv_cancel]
        rfl
      have hinj : Set.InjOn (fun Z => Z * toBMat x) (↑Yfin : Set (BMat (Fin 3))) := by
        intro Z1 _ Z2 _ h
        have h' := congrArg (· * toBMat x⁻¹) h
        simp only [Matrix.mul_assoc, hxinv, Matrix.mul_one] at h'
        exact h'
      obtain ⟨Z, hZ, hZX⟩ := ((hfin.injOn_iff_bijOn_of_mapsTo hmaps).mp hinj).surjOn hX
      have hZ' : X * toBMat x⁻¹ = Z := by
        rw [← hZX]
        simp only [Matrix.mul_assoc, hxinv, Matrix.mul_one]
      rw [hZ']
      exact hZ
  have h1 : (1 : BMat (Fin 3)) ∈ Yfin := by
    rw [mem_Yfin]
    exact ⟨IDc, IDc_mem_H, IDc, IDc_mem_T, by rw [decB_IDc, Matrix.one_mul]⟩
  simpa using key 1 h1

lemma card_G2_le : Nat.card G2two ≤ 12096 := by
  have h1 : Nat.card G2two ≤ Nat.card Yfin := by
    apply Nat.card_le_card_of_injective (fun M : G2two => (⟨toBMat M.1, G2_sub M.1 M.2⟩ : Yfin))
    intro a b h
    have h' := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    exact h'
  rw [Nat.card_eq_finsetCard] at h1
  calc Nat.card G2two ≤ Yfin.card := h1
    _ ≤ (Hset.toFinset ×ˢ Tset.toFinset).card := by rw [Yfin]; exact Finset.card_image_le
    _ = Hset.toFinset.card * Tset.toFinset.card := Finset.card_product _ _
    _ ≤ Hset.length * Tset.length :=
        Nat.mul_le_mul (List.toFinset_card_le _) (List.toFinset_card_le _)
    _ = 12096 := by rw [Hset_len, Tset_len]

def Sm (d o : Fin 3 → ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![d 0, o 2, o 1; o 2, d 1, o 0; o 1, o 0, d 2]

lemma Sm_transpose (d o : Fin 3 → ZMod 2) : (Sm d o)ᵀ = Sm d o := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

def Mx (A : GL (Fin 3) (ZMod 2)) (d o : Fin 3 → ZMod 2) : BMat (Fin 3) :=
  Matrix.fromBlocks (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 (Sm d o * (A : Matrix _ _ _))
    ((A⁻¹ : GL (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2))ᵀ

lemma Mx_mem (A : GL (Fin 3) (ZMod 2)) (d o : Fin 3 → ZMod 2) :
    Mx A d o ∈ Matrix.symplecticGroup (Fin 3) (ZMod 2) := by
  unfold Mx
  rw [SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Sm_transpose, Matrix.mul_assoc]
  · simp
  · have h : ((A⁻¹ : GL (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2)) *
        (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [Matrix.mul_zero, sub_zero, ← Matrix.transpose_mul, h,
      Matrix.transpose_one]

def MxSp (A : GL (Fin 3) (ZMod 2)) (d o : Fin 3 → ZMod 2) : Sp (Fin 3) :=
  ⟨Mx A d o, Mx_mem A d o⟩

lemma mem_P_of (g : Sp (Fin 3)) (hg : ∀ v ∈ Zlag (Fin 3), g • v ∈ Zlag (Fin 3)) :
    g ∈ P (Fin 3) := by
  unfold P stabSp
  rw [MulAction.mem_stabilizer_iff]
  have hsub : g • Zlag (Fin 3) ⊆ Zlag (Fin 3) := by
    rintro _ ⟨v, hv, rfl⟩
    exact hg v hv
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_smul_set]) (Set.toFinite _)

lemma MxSp_mem (A : GL (Fin 3) (ZMod 2)) (d o : Fin 3 → ZMod 2) : MxSp A d o ∈ P (Fin 3) := by
  apply mem_P_of
  intro v hv i
  change (Mx A d o *ᵥ v) (Sum.inl i) = 0
  simp only [Zlag, Set.mem_ofPred_eq] at hv
  simp [Mx, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hv]

lemma MxSp_inj : Function.Injective
    (fun x : GL (Fin 3) (ZMod 2) × (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) =>
      (⟨MxSp x.1 x.2.1 x.2.2, MxSp_mem x.1 x.2.1 x.2.2⟩ : P (Fin 3))) := by
  rintro ⟨A, d, o⟩ ⟨A', d', o'⟩ h
  have h1 : Mx A d o = Mx A' d' o' := by
    have := congrArg (fun x : P (Fin 3) => ((x : Sp (Fin 3)) : BMat (Fin 3))) h
    exact this
  unfold Mx at h1
  rw [Matrix.fromBlocks_inj] at h1
  obtain ⟨hA, -, hS, -⟩ := h1
  have hA' : A = A' := Units.ext hA
  subst hA'
  have hS' : Sm d o = Sm d' o' := by
    have h : (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) *
        ((A⁻¹ : GL (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2)) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    have := congrArg (fun X => X * ((A⁻¹ : GL (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2))) hS
    simpa only [Matrix.mul_assoc, h, Matrix.mul_one] using this
  have hd : d = d' := by
    funext i
    fin_cases i
    · exact congrFun (congrFun hS' 0) 0
    · exact congrFun (congrFun hS' 1) 1
    · exact congrFun (congrFun hS' 2) 2
  have ho : o = o' := by
    funext i
    fin_cases i
    · exact congrFun (congrFun hS' 1) 2
    · exact congrFun (congrFun hS' 0) 2
    · exact congrFun (congrFun hS' 0) 1
  rw [hd, ho]

lemma card_P_ge : 10752 ≤ Nat.card (P (Fin 3)) := by
  have h := Nat.card_le_card_of_injective _ MxSp_inj
  rw [Nat.card_prod, Nat.card_prod, Matrix.card_GL_field] at h
  simpa [Nat.card_eq_fintype_card, ZMod.card, Fin.prod_univ_three] using h


end P2M_52a4335e

theorem solution (K : Subgroup (Sp (Fin 3))) (hK : K ≤ G2two)
    (hcard : Nat.card (P (Fin 3)) < Nat.card K) : K = G2two := by
  have hP := P2M_52a4335e.card_P_ge
  have hG := P2M_52a4335e.card_G2_le
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hK
  have hGpos : 0 < Nat.card G2two := Nat.card_pos
  rcases m with _ | _ | m
  · rw [Nat.mul_zero] at hm
    omega
  · exact Subgroup.eq_of_le_of_card_ge hK (by rw [hm, Nat.mul_one])
  · exfalso
    have h2 : Nat.card K * 2 ≤ Nat.card K * (m + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
