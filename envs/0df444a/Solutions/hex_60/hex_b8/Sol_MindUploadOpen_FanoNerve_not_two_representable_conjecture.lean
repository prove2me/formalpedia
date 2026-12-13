-- Prove2me | solution 1 for MindUploadOpen.FanoNerve.not_two_representable_conjecture
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:05:20.046613+00:00
-- url     : https://prove2.me/submissions/3a0e8678-8c89-4037-adb7-aef5a7ebb81e

import Mathlib
import Definitions.hex_c5.hex_af.Def_MOP_UnitDistanceColoring
import Definitions.hex_ec.hex_20.Def_MOP_FanoComplex
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions MindUploadOpen.FanoNerve

namespace P09Fano

def H (a b c : ℝ) : Set (Fin 2 → ℝ) := {x | a * x 0 + b * x 1 ≤ c}

lemma H_convex (a b c : ℝ) : Convex ℝ (H a b c) := by
  intro x hx y hy s t hs ht hst
  simp only [H, Set.mem_setOf_eq] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e : a * (s * x 0 + t * y 0) + b * (s * x 1 + t * y 1)
      = s * (a * x 0 + b * x 1) + t * (a * y 0 + b * y 1) := by ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hx hs
  have h2 := mul_le_mul_of_nonneg_left hy ht
  calc s * (a * x 0 + b * x 1) + t * (a * y 0 + b * y 1) ≤ s * c + t * c := by linarith
    _ = c := by rw [← add_mul, hst, one_mul]

def U : Fin 7 → Set (Fin 2 → ℝ) := ![H (-20) (13) (-19) ∩ H (3) (-1) (19) ∩ H (-10) (-3) (19),
  H (-2) (-3) (11) ∩ H (3) (17) (-29) ∩ H (-1) (-14) (43),
  H (0) (1) (-3) ∩ H (-3) (-1) (9) ∩ H (7) (2) (-13),
  H (-9) (8) (28) ∩ H (-1) (-1) (5) ∩ H (10) (-7) (1),
  H (21) (1) (269) ∩ H (5) (-2) (73) ∩ H (-41) (7) (-373),
  H (2) (1) (-9) ∩ H (-23) (-9) (101) ∩ H (11) (3) (-17),
  H (9) (-11) (161) ∩ H (1) (15) (-47) ∩ H (-5) (-2) (16)]

lemma U_convex (i : Fin 7) : Convex ℝ (U i) := by
  fin_cases i <;>
    exact ((H_convex _ _ _).inter (H_convex _ _ _)).inter (H_convex _ _ _)

lemma memU0 (x : Fin 2 → ℝ) : x ∈ U 0 ↔ (((-20) * x 0 + (13) * x 1 ≤ (-19)) ∧ ((3) * x 0 + (-1) * x 1 ≤ (19))) ∧ ((-10) * x 0 + (-3) * x 1 ≤ (19)) := Iff.rfl

lemma memU1 (x : Fin 2 → ℝ) : x ∈ U 1 ↔ (((-2) * x 0 + (-3) * x 1 ≤ (11)) ∧ ((3) * x 0 + (17) * x 1 ≤ (-29))) ∧ ((-1) * x 0 + (-14) * x 1 ≤ (43)) := Iff.rfl

lemma memU2 (x : Fin 2 → ℝ) : x ∈ U 2 ↔ (((0) * x 0 + (1) * x 1 ≤ (-3)) ∧ ((-3) * x 0 + (-1) * x 1 ≤ (9))) ∧ ((7) * x 0 + (2) * x 1 ≤ (-13)) := Iff.rfl

lemma memU3 (x : Fin 2 → ℝ) : x ∈ U 3 ↔ (((-9) * x 0 + (8) * x 1 ≤ (28)) ∧ ((-1) * x 0 + (-1) * x 1 ≤ (5))) ∧ ((10) * x 0 + (-7) * x 1 ≤ (1)) := Iff.rfl

lemma memU4 (x : Fin 2 → ℝ) : x ∈ U 4 ↔ (((21) * x 0 + (1) * x 1 ≤ (269)) ∧ ((5) * x 0 + (-2) * x 1 ≤ (73))) ∧ ((-41) * x 0 + (7) * x 1 ≤ (-373)) := Iff.rfl

lemma memU5 (x : Fin 2 → ℝ) : x ∈ U 5 ↔ (((2) * x 0 + (1) * x 1 ≤ (-9)) ∧ ((-23) * x 0 + (-9) * x 1 ≤ (101))) ∧ ((11) * x 0 + (3) * x 1 ≤ (-17)) := Iff.rfl

lemma memU6 (x : Fin 2 → ℝ) : x ∈ U 6 ↔ (((9) * x 0 + (-11) * x 1 ≤ (161)) ∧ ((1) * x 0 + (15) * x 1 ≤ (-47))) ∧ ((-5) * x 0 + (-2) * x 1 ≤ (16)) := Iff.rfl

lemma bad_0_1_3 (x : Fin 2 → ℝ) : x ∈ U 0 → x ∈ U 1 → x ∈ U 3 → False := by
  rw [memU0, memU1, memU3]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_0_1_4 (x : Fin 2 → ℝ) : x ∈ U 0 → x ∈ U 1 → x ∈ U 4 → False := by
  rw [memU0, memU1, memU4]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_0_1_5 (x : Fin 2 → ℝ) : x ∈ U 0 → x ∈ U 1 → x ∈ U 5 → False := by
  rw [memU0, memU1, memU5]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_0_1_6 (x : Fin 2 → ℝ) : x ∈ U 0 → x ∈ U 1 → x ∈ U 6 → False := by
  rw [memU0, memU1, memU6]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_0_2_3 (x : Fin 2 → ℝ) : x ∈ U 0 → x ∈ U 2 → x ∈ U 3 → False := by
  rw [memU0, memU2, memU3]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_0_2_4 (x : Fin 2 → ℝ) : x ∈ U 0 → x ∈ U 2 → x ∈ U 4 → False := by
  rw [memU0, memU2, memU4]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_0_2_5 (x : Fin 2 → ℝ) : x ∈ U 0 → x ∈ U 2 → x ∈ U 5 → False := by
  rw [memU0, memU2, memU5]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_0_2_6 (x : Fin 2 → ℝ) : x ∈ U 0 → x ∈ U 2 → x ∈ U 6 → False := by
  rw [memU0, memU2, memU6]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_0_3_5 (x : Fin 2 → ℝ) : x ∈ U 0 → x ∈ U 3 → x ∈ U 5 → False := by
  rw [memU0, memU3, memU5]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_0_3_6 (x : Fin 2 → ℝ) : x ∈ U 0 → x ∈ U 3 → x ∈ U 6 → False := by
  rw [memU0, memU3, memU6]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_0_4_5 (x : Fin 2 → ℝ) : x ∈ U 0 → x ∈ U 4 → x ∈ U 5 → False := by
  rw [memU0, memU4, memU5]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_0_4_6 (x : Fin 2 → ℝ) : x ∈ U 0 → x ∈ U 4 → x ∈ U 6 → False := by
  rw [memU0, memU4, memU6]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_1_2_3 (x : Fin 2 → ℝ) : x ∈ U 1 → x ∈ U 2 → x ∈ U 3 → False := by
  rw [memU1, memU2, memU3]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_1_2_4 (x : Fin 2 → ℝ) : x ∈ U 1 → x ∈ U 2 → x ∈ U 4 → False := by
  rw [memU1, memU2, memU4]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_1_2_5 (x : Fin 2 → ℝ) : x ∈ U 1 → x ∈ U 2 → x ∈ U 5 → False := by
  rw [memU1, memU2, memU5]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_1_2_6 (x : Fin 2 → ℝ) : x ∈ U 1 → x ∈ U 2 → x ∈ U 6 → False := by
  rw [memU1, memU2, memU6]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_1_3_4 (x : Fin 2 → ℝ) : x ∈ U 1 → x ∈ U 3 → x ∈ U 4 → False := by
  rw [memU1, memU3, memU4]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_1_3_6 (x : Fin 2 → ℝ) : x ∈ U 1 → x ∈ U 3 → x ∈ U 6 → False := by
  rw [memU1, memU3, memU6]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_1_4_5 (x : Fin 2 → ℝ) : x ∈ U 1 → x ∈ U 4 → x ∈ U 5 → False := by
  rw [memU1, memU4, memU5]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_1_5_6 (x : Fin 2 → ℝ) : x ∈ U 1 → x ∈ U 5 → x ∈ U 6 → False := by
  rw [memU1, memU5, memU6]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_2_3_4 (x : Fin 2 → ℝ) : x ∈ U 2 → x ∈ U 3 → x ∈ U 4 → False := by
  rw [memU2, memU3, memU4]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_2_3_5 (x : Fin 2 → ℝ) : x ∈ U 2 → x ∈ U 3 → x ∈ U 5 → False := by
  rw [memU2, memU3, memU5]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_2_4_6 (x : Fin 2 → ℝ) : x ∈ U 2 → x ∈ U 4 → x ∈ U 6 → False := by
  rw [memU2, memU4, memU6]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_2_5_6 (x : Fin 2 → ℝ) : x ∈ U 2 → x ∈ U 5 → x ∈ U 6 → False := by
  rw [memU2, memU5, memU6]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_3_4_5 (x : Fin 2 → ℝ) : x ∈ U 3 → x ∈ U 4 → x ∈ U 5 → False := by
  rw [memU3, memU4, memU5]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_3_4_6 (x : Fin 2 → ℝ) : x ∈ U 3 → x ∈ U 4 → x ∈ U 6 → False := by
  rw [memU3, memU4, memU6]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_3_5_6 (x : Fin 2 → ℝ) : x ∈ U 3 → x ∈ U 5 → x ∈ U 6 → False := by
  rw [memU3, memU5, memU6]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma bad_4_5_6 (x : Fin 2 → ℝ) : x ∈ U 4 → x ∈ U 5 → x ∈ U 6 → False := by
  rw [memU4, memU5, memU6]
  rintro ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩ ⟨⟨h7, h8⟩, h9⟩
  linarith

lemma tri_false {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : p → q → r → False) : (decide p && decide q && decide r) = false := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]
  exact h hp hq hr

lemma comb0 (a0 a1 a2 a3 a4 a5 a6 : Bool) :
    (a0 && a1 && a3) = false →
    (a0 && a1 && a4) = false →
    (a0 && a1 && a5) = false →
    (a0 && a1 && a6) = false →
    (a0 && a2 && a3) = false →
    (a0 && a2 && a4) = false →
    (a0 && a2 && a5) = false →
    (a0 && a2 && a6) = false →
    (a0 && a3 && a5) = false →
    (a0 && a3 && a6) = false →
    (a0 && a4 && a5) = false →
    (a0 && a4 && a6) = false →
    (a1 && a2 && a3) = false →
    (a1 && a2 && a4) = false →
    (a1 && a2 && a5) = false →
    (a1 && a2 && a6) = false →
    (a1 && a3 && a4) = false →
    (a1 && a3 && a6) = false →
    (a1 && a4 && a5) = false →
    (a1 && a5 && a6) = false →
    (a2 && a3 && a4) = false →
    (a2 && a3 && a5) = false →
    (a2 && a4 && a6) = false →
    (a2 && a5 && a6) = false →
    (a3 && a4 && a5) = false →
    (a3 && a4 && a6) = false →
    (a3 && a5 && a6) = false →
    (a4 && a5 && a6) = false →
    (a3 || a4 || a5 || a6) = false ∨
    (a1 || a2 || a5 || a6) = false ∨
    (a1 || a2 || a3 || a4) = false ∨
    (a0 || a2 || a4 || a6) = false ∨
    (a0 || a2 || a3 || a5) = false ∨
    (a0 || a1 || a4 || a5) = false ∨
    (a0 || a1 || a3 || a6) = false := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;> simp

def pt (a b : ℝ) : Fin 2 → ℝ := ![a, b]

open Classical in
lemma represents : RepresentsNerve 2 := by
  refine ⟨U, U_convex, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx⟩
    have key := comb0 (decide (x ∈ U 0)) (decide (x ∈ U 1)) (decide (x ∈ U 2))
      (decide (x ∈ U 3)) (decide (x ∈ U 4)) (decide (x ∈ U 5)) (decide (x ∈ U 6))
      (tri_false (bad_0_1_3 x))
      (tri_false (bad_0_1_4 x))
      (tri_false (bad_0_1_5 x))
      (tri_false (bad_0_1_6 x))
      (tri_false (bad_0_2_3 x))
      (tri_false (bad_0_2_4 x))
      (tri_false (bad_0_2_5 x))
      (tri_false (bad_0_2_6 x))
      (tri_false (bad_0_3_5 x))
      (tri_false (bad_0_3_6 x))
      (tri_false (bad_0_4_5 x))
      (tri_false (bad_0_4_6 x))
      (tri_false (bad_1_2_3 x))
      (tri_false (bad_1_2_4 x))
      (tri_false (bad_1_2_5 x))
      (tri_false (bad_1_2_6 x))
      (tri_false (bad_1_3_4 x))
      (tri_false (bad_1_3_6 x))
      (tri_false (bad_1_4_5 x))
      (tri_false (bad_1_5_6 x))
      (tri_false (bad_2_3_4 x))
      (tri_false (bad_2_3_5 x))
      (tri_false (bad_2_4_6 x))
      (tri_false (bad_2_5_6 x))
      (tri_false (bad_3_4_5 x))
      (tri_false (bad_3_4_6 x))
      (tri_false (bad_3_5_6 x))
      (tri_false (bad_4_5_6 x))
    rcases key with h | h | h | h | h | h | h
    · refine ⟨{0, 1, 2}, by simp [triples], fun i hi => ?_⟩
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := h
      have hxi := hx i hi
      revert hxi
      fin_cases i <;> intro hh <;> first | decide | exact absurd hh n1 | exact absurd hh n2 | exact absurd hh n3 | exact absurd hh n4
    · refine ⟨{0, 3, 4}, by simp [triples], fun i hi => ?_⟩
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := h
      have hxi := hx i hi
      revert hxi
      fin_cases i <;> intro hh <;> first | decide | exact absurd hh n1 | exact absurd hh n2 | exact absurd hh n3 | exact absurd hh n4
    · refine ⟨{0, 5, 6}, by simp [triples], fun i hi => ?_⟩
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := h
      have hxi := hx i hi
      revert hxi
      fin_cases i <;> intro hh <;> first | decide | exact absurd hh n1 | exact absurd hh n2 | exact absurd hh n3 | exact absurd hh n4
    · refine ⟨{1, 3, 5}, by simp [triples], fun i hi => ?_⟩
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := h
      have hxi := hx i hi
      revert hxi
      fin_cases i <;> intro hh <;> first | decide | exact absurd hh n1 | exact absurd hh n2 | exact absurd hh n3 | exact absurd hh n4
    · refine ⟨{1, 4, 6}, by simp [triples], fun i hi => ?_⟩
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := h
      have hxi := hx i hi
      revert hxi
      fin_cases i <;> intro hh <;> first | decide | exact absurd hh n1 | exact absurd hh n2 | exact absurd hh n3 | exact absurd hh n4
    · refine ⟨{2, 3, 6}, by simp [triples], fun i hi => ?_⟩
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := h
      have hxi := hx i hi
      revert hxi
      fin_cases i <;> intro hh <;> first | decide | exact absurd hh n1 | exact absurd hh n2 | exact absurd hh n3 | exact absurd hh n4
    · refine ⟨{2, 4, 5}, by simp [triples], fun i hi => ?_⟩
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := h
      have hxi := hx i hi
      revert hxi
      fin_cases i <;> intro hh <;> first | decide | exact absurd hh n1 | exact absurd hh n2 | exact absurd hh n3 | exact absurd hh n4
  · rintro ⟨t, ht, hst⟩
    simp only [triples, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨pt (-1) (-3), fun i hi => ?_⟩
      have := hst hi; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl|rfl|rfl <;>
        simp only [memU0, memU1, memU2, memU3, memU4, memU5, memU6, pt,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    · refine ⟨pt (12) (17), fun i hi => ?_⟩
      have := hst hi; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl|rfl|rfl <;>
        simp only [memU0, memU1, memU2, memU3, memU4, memU5, memU6, pt,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    · refine ⟨pt (2) (-13), fun i hi => ?_⟩
      have := hst hi; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl|rfl|rfl <;>
        simp only [memU0, memU1, memU2, memU3, memU4, memU5, memU6, pt,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    · refine ⟨pt (-4) (-1), fun i hi => ?_⟩
      have := hst hi; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl|rfl|rfl <;>
        simp only [memU0, memU1, memU2, memU3, memU4, memU5, memU6, pt,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    · refine ⟨pt (13) (-4), fun i hi => ?_⟩
      have := hst hi; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl|rfl|rfl <;>
        simp only [memU0, memU1, memU2, memU3, memU4, memU5, memU6, pt,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    · refine ⟨pt (-2) (-3), fun i hi => ?_⟩
      have := hst hi; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl|rfl|rfl <;>
        simp only [memU0, memU1, memU2, memU3, memU4, memU5, memU6, pt,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    · refine ⟨pt (5) (-24), fun i hi => ?_⟩
      have := hst hi; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl|rfl|rfl <;>
        simp only [memU0, memU1, memU2, memU3, memU4, memU5, memU6, pt,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

end P09Fano

theorem solution : ¬ (¬ RepresentsNerve 2) := fun h => h P09Fano.represents
