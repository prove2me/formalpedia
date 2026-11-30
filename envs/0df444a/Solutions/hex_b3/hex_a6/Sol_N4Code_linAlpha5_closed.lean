-- Prove2me | solution 1 for N4Code.linAlpha5_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:34.395002+00:00
-- url     : https://prove2.me/submissions/75207a3e-2df0-46e9-937a-386ccf27a0e2

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_b4.hex_d1.Thm_N4Code_linear_dRow0
import Theorems.hex_83.hex_8e.Thm_N4Code_linear_dRow1
import Theorems.hex_67.hex_38.Thm_N4Code_linear_dRow2
import Theorems.hex_3c.hex_1e.Thm_N4Code_linear_dRow3
import Theorems.hex_9b.hex_fe.Thm_P2M_N4Code_linY5_false_iff__b36804431ac5
import Theorems.hex_ae.hex_ed.Thm_N4Code_linear_count_words_false
import Theorems.hex_b6.hex_ff.Thm_N4Code_linAlpha5_eq_two_mul
import Theorems.hex_97.hex_a1.Thm_N4Code_two_mul_lt_of_odd

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hge : m ≤ d) (hn56 : n5 ≤ n6) (hn53 : n5 ≤ n3)
    (hln : d ≤ n5 + m - 1) :
    linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d =
      2 * (∑ w3t ∈ Finset.Icc (d + 1 - m) (n5 + m - (d + 1)),
        Nat.choose (n3 - 1) (w3t + m - k) *
          (Nat.choose n5 (d - m) * Nat.choose n6 (k - w3t))) := by
  have hkdiv : (n5 + n6) / 2 = k := by
    rw [hk, Nat.mul_div_right k (by decide : 0 < 2)]
  rw [linAlpha5_eq_two_mul d hn3]
  have hkm : k ≤ m := by
    have h1 : 2 * k ≤ 2 * m + 1 := by omega
    by_contra h
    have hgt : m < k := by omega
    omega
  -- decompose the Y5-with-`y 0 = false` filter over the w̃₃ range
  have hrange (y : Word (n3 + n5 + n6))
      (hw : 2 * w_i (linearCode n3 n5 n6) 3 y + (n5 + n6) ≥ 2 * d + 2 ∧
        2 * w_i (linearCode n3 n5 n6) 3 y + 2 * d ≤ n3 + n5 + 2 * m - 2) :
      d + 1 - m ≤ w_i (linearCode n3 n5 n6) 3 y + k - m ∧
        w_i (linearCode n3 n5 n6) 3 y + k - m ≤ n5 + m - (d + 1) := by
    constructor
    · have h1 : 2 * w_i (linearCode n3 n5 n6) 3 y ≥ 2 * (d + 1 - k) := by omega
      have hw3ge : w_i (linearCode n3 n5 n6) 3 y ≥ d + 1 - k := by omega
      omega
    · have hle : 2 * w_i (linearCode n3 n5 n6) 3 y ≤ n3 + n5 + 2 * m - 2 * d - 2 := by omega
      have hle2 : 2 * (w_i (linearCode n3 n5 n6) 3 y + k - m) ≤
          2 * (n5 + m - (d + 1)) + 1 := by omega
      have hlt2 : 2 * (w_i (linearCode n3 n5 n6) 3 y + k - m) <
          2 * (n5 + m - (d + 1)) + 1 :=
        two_mul_lt_of_odd ⟨n5 + m - (d + 1), by omega⟩ hle2
      omega
  have hfilter :
      (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
        linY5 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ∧
        dCode (linearCode n3 n5 n6) y = d ∧ y ⟨0, by omega⟩ = false) =
      Finset.biUnion (Finset.Icc (d + 1 - m) (n5 + m - (d + 1))) fun w3t =>
        Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
          w_i (linearCode n3 n5 n6) 3 y = w3t + m - k ∧
            w_i (linearCode n3 n5 n6) 5 y = d - m ∧
            w_i (linearCode n3 n5 n6) 6 y = k - w3t ∧
            y ⟨0, by omega⟩ = false := by
    ext y
    constructor
    · intro hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hY, hd, hyt⟩
      have hw := (linY5_false_iff' y hn3 hpar hm hyt hd hge hn56).1 hY
      have hr := hrange y ⟨hw.2.2.1, hw.2.2.2⟩
      refine Finset.mem_biUnion.mpr ⟨w_i (linearCode n3 n5 n6) 3 y + k - m, ?_, ?_⟩
      · exact Finset.mem_Icc.mpr hr
      · have hw3 : w_i (linearCode n3 n5 n6) 3 y =
            (w_i (linearCode n3 n5 n6) 3 y + k - m) + m - k := by omega
        have hw6 : w_i (linearCode n3 n5 n6) 6 y =
            k - (w_i (linearCode n3 n5 n6) 3 y + k - m) := by omega
        exact Finset.mem_filter.mpr ⟨by simp, ⟨hw3, hw.1, hw6, hyt⟩⟩
    · intro hy
      rcases Finset.mem_biUnion.mp hy with ⟨w3t, hw3t, hyw⟩
      rcases (Finset.mem_filter.mp hyw).2 with ⟨hw3, hw5, hw6, hyt⟩
      have hw3tge : d + 1 - m ≤ w3t := (Finset.mem_Icc.mp hw3t).1
      have hw3tle : w3t ≤ n5 + m - (d + 1) := (Finset.mem_Icc.mp hw3t).2
      have hw3leM : w_i (linearCode n3 n5 n6) 3 y ≤ m := by omega
      have hw3tlek : w3t ≤ k := by omega
      have hw3tgek : k ≤ w3t + m := by omega
      have hd0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y = d := by
        have hdr : dRow (linearCode n3 n5 n6) ⟨0, by omega⟩ y =
            w_i (linearCode n3 n5 n6) 3 y + w_i (linearCode n3 n5 n6) 5 y +
              w_i (linearCode n3 n5 n6) 6 y := by
          simpa using (linear_dRow0 (n3 := n3) (n5 := n5) (n6 := n6) y)
        rw [hdr, hw3, hw5, hw6]
        omega
      have hd1 : d + 2 ≤ dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y := by
        have hdr : dRow (linearCode n3 n5 n6) ⟨1, by omega⟩ y =
            w_i (linearCode n3 n5 n6) 3 y + (n5 - w_i (linearCode n3 n5 n6) 5 y) +
              (n6 - w_i (linearCode n3 n5 n6) 6 y) := by
          simpa using (linear_dRow1 (n3 := n3) (n5 := n5) (n6 := n6) y)
        rw [hdr, hw3, hw5, hw6]
        omega
      have hd2 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y + 1 =
          dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := by
        have hdr : dRow (linearCode n3 n5 n6) ⟨2, by omega⟩ y =
            (n3 - w_i (linearCode n3 n5 n6) 3 y) +
              w_i (linearCode n3 n5 n6) 5 y +
                (n6 - w_i (linearCode n3 n5 n6) 6 y) := by
          simpa using (linear_dRow2 (n3 := n3) (n5 := n5) (n6 := n6) y)
        rw [hdr, hw3, hw5, hw6]
        omega
      have hd3 : d + 2 ≤ dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by
        have hdr : dRow (linearCode n3 n5 n6) ⟨3, by omega⟩ y =
            (n3 - w_i (linearCode n3 n5 n6) 3 y) +
              (n5 - w_i (linearCode n3 n5 n6) 5 y) +
                w_i (linearCode n3 n5 n6) 6 y := by
          simpa using (linear_dRow3 (n3 := n3) (n5 := n5) (n6 := n6) y)
        rw [hdr, hw3, hw5, hw6]
        omega
      have hdC : dCode (linearCode n3 n5 n6) y = d := by
        change min (dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y)
            (min (dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
              (min (dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y) (dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y))) =
            d
        have hle1 : d ≤
            min (dRow (linearCode n3 n5 n6) ⟨1, by omega⟩ y)
              (min (dRow (linearCode n3 n5 n6) ⟨2, by omega⟩ y) (dRow (linearCode n3 n5 n6) ⟨3, by omega⟩ y)) := by omega
        rw [hd0, min_eq_left hle1]
      have hY : linY5 (linearCode n3 n5 n6) ⟨0, by omega⟩ y := by
        apply (linY5_false_iff' y hn3 hpar hm hyt hdC hge hn56).2
        constructor
        · exact hw5
        · constructor
          · have hmw3 : m - w_i (linearCode n3 n5 n6) 3 y =
                k - w3t := by omega
            simpa [hmw3] using hw6
          · constructor
            · have hge' : 2 * w_i (linearCode n3 n5 n6) 3 y + (n5 + n6) ≥ 2 * d + 2 := by omega
              exact hge'
            · have hle' : 2 * w_i (linearCode n3 n5 n6) 3 y + 2 * d ≤ n3 + n5 + 2 * m - 2 := by omega
              exact hle'
      exact Finset.mem_filter.mpr ⟨by simp, ⟨hY, hdC, hyt⟩⟩
  have hdisj : ((Finset.Icc (d + 1 - m) (n5 + m - (d + 1)) : Set ℕ).PairwiseDisjoint fun w3t =>
      Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
        w_i (linearCode n3 n5 n6) 3 y = w3t + m - k ∧
          w_i (linearCode n3 n5 n6) 5 y = d - m ∧
          w_i (linearCode n3 n5 n6) 6 y = k - w3t ∧
          y ⟨0, by omega⟩ = false) := by
    intro a ha b hb hab
    change Disjoint
      (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
        w_i (linearCode n3 n5 n6) 3 y = a + m - k ∧
          w_i (linearCode n3 n5 n6) 5 y = d - m ∧
          w_i (linearCode n3 n5 n6) 6 y = k - a ∧ y ⟨0, by omega⟩ = false)
      (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
        w_i (linearCode n3 n5 n6) 3 y = b + m - k ∧
          w_i (linearCode n3 n5 n6) 5 y = d - m ∧
          w_i (linearCode n3 n5 n6) 6 y = k - b ∧ y ⟨0, by omega⟩ = false)
    rw [Finset.disjoint_left]
    intro y hya hyb
    have hwa : w_i (linearCode n3 n5 n6) 3 y = a + m - k :=
      (Finset.mem_filter.mp hya).2.1
    have hwb : w_i (linearCode n3 n5 n6) 3 y = b + m - k :=
      (Finset.mem_filter.mp hyb).2.1
    have hma : a + m - k = b + m - k := hwa.symm.trans hwb
    omega
  rw [hfilter, Finset.card_biUnion hdisj]
  -- each subfilter has the binomial count
  apply congrArg (fun x : ℕ => 2 * x)
  apply Finset.sum_congr rfl
  intro w3t hw3t
  have hw3tlek : w3t ≤ k := by
    have hw3tu : w3t ≤ n5 + m - (d + 1) := (Finset.mem_Icc.mp hw3t).2
    omega
  have hw3tgek : k ≤ w3t + m := by omega
  have hdm : d - m ≤ n5 := by
    have hd : d ≤ n5 + m := by omega
    omega
  have hw3idx : w3t + m - k ≤ n3 - 1 := by
    have hw3tu : w3t ≤ n5 + m - (d + 1) := (Finset.mem_Icc.mp hw3t).2
    have hdge : m ≤ d := hge
    omega
  have hfilter' : (Finset.univ.filter (fun y : Word (n3 + n5 + n6) =>
      y ⟨0, by omega⟩ = false ∧ w_i (linearCode n3 n5 n6) 3 y = w3t + m - k ∧
        w_i (linearCode n3 n5 n6) 5 y = d - m ∧
        w_i (linearCode n3 n5 n6) 6 y = k - w3t)) =
      (Finset.univ.filter (fun y : Word (n3 + n5 + n6) =>
        w_i (linearCode n3 n5 n6) 3 y = w3t + m - k ∧
          w_i (linearCode n3 n5 n6) 5 y = d - m ∧
          w_i (linearCode n3 n5 n6) 6 y = k - w3t ∧ y ⟨0, by omega⟩ = false)) := by
    ext y
    simp
    tauto
  rw [← congrArg Finset.card hfilter']
  rw [linear_count_words_false n3 n5 n6 (w3t + m - k) (d - m) (k - w3t) hn3]
  ac_rfl
end N4Code
