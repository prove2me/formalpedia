-- Prove2me | solution 1 for GenTuranHard.eq_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:14:59.715495+00:00
-- url     : https://prove2.me/submissions/7d5c39cb-5543-4a4b-a878-4a5c812806ac

import Mathlib
import Definitions.hex_39.hex_6e.Def_GenTuranHard_A0
import Definitions.hex_77.hex_6f.Def_GenTuranHard_Zgraph

set_option autoImplicit false

open GenTuranHard

private theorem a179_iterLeaf_size (x : List ℕ) (G : FinGraph) :
    (iterLeaf x G).1 = G.1 * (x.map (· + 1)).prod := by
  induction x with
  | nil => simp [iterLeaf]
  | cons a xs ih =>
    change (iterLeaf xs G).1 + (iterLeaf xs G).1 * a = _
    rw [ih]
    simp only [List.map_cons, List.prod_cons]
    ring

private theorem a179_dList_length (t s : ℕ) : (dList t s).length = s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [dList, List.length_cons, ih]

private theorem a179_prod_bound (N : ℕ) (hN : 1 ≤ N) (ds : List ℕ) :
    (ds.map (fun d => N ^ d + 1)).prod ≤ 2 ^ ds.length * N ^ ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hp : 1 ≤ N ^ d := one_le_pow₀ hN
    have hfac : N ^ d + 1 ≤ 2 * N ^ d := by omega
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
    calc
      (N ^ d + 1) * (ds.map (fun e => N ^ e + 1)).prod ≤
          (2 * N ^ d) * (2 ^ ds.length * N ^ ds.sum) := Nat.mul_le_mul hfac ih
      _ = 2 ^ (ds.length + 1) * N ^ (d + ds.sum) := by
        rw [pow_succ, pow_add]
        ring

theorem solution (t : ℕ) (G : FinGraph) (B : ℕ) :
    (Zgraph (xVec t G.1) G B).1 = G.1 * ((xVec t G.1).map (· + 1)).prod * B ∧
      G.1 * ((xVec t G.1).map (· + 1)).prod * B =
        B * G.1 * ((dList t (t - 2)).map (fun d => G.1 ^ d + 1)).prod ∧
      B * G.1 * ((dList t (t - 2)).map (fun d => G.1 ^ d + 1)).prod ≤
        2 ^ (t - 2) * B * G.1 ^ (1 + (dList t (t - 2)).sum) := by
  constructor
  · change (iterLeaf (xVec t G.1) G).1 * B = _
    rw [a179_iterLeaf_size]
  constructor
  · simp only [xVec, List.map_map, Function.comp_def]
    ring
  · by_cases hN : G.1 = 0
    · simp [hN]
    · have hb := Nat.mul_le_mul_left (B * G.1)
        (a179_prod_bound G.1 (Nat.one_le_iff_ne_zero.mpr hN) (dList t (t - 2)))
      rw [a179_dList_length] at hb
      calc
        B * G.1 * ((dList t (t - 2)).map (fun d => G.1 ^ d + 1)).prod ≤
            B * G.1 * (2 ^ (t - 2) * G.1 ^ (dList t (t - 2)).sum) := hb
        _ = 2 ^ (t - 2) * B * G.1 ^ (1 + (dList t (t - 2)).sum) := by
          rw [pow_add, pow_one]
          ring

