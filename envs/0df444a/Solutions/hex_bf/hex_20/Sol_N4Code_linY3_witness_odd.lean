-- Prove2me | solution 1 for N4Code.linY3_witness_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:38:34.030086+00:00
-- url     : https://prove2.me/submissions/ea74bac7-d415-4681-93e9-b2830c47356f

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_b4.hex_d1.Thm_N4Code_linear_dRow0
import Theorems.hex_83.hex_8e.Thm_N4Code_linear_dRow1
import Theorems.hex_67.hex_38.Thm_N4Code_linear_dRow2
import Theorems.hex_3c.hex_1e.Thm_N4Code_linear_dRow3
import Theorems.hex_ed.hex_31.Thm_N4Code_linY3_weights_true
import Theorems.hex_df.hex_ff.Thm_N4Code_linearWitness_w3
import Theorems.hex_18.hex_cd.Thm_N4Code_linearWitness_w5
import Theorems.hex_dd.hex_5f.Thm_N4Code_linearWitness_w6
import Theorems.hex_50.hex_79.Thm_N4Code_linearWitness_t

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (hn3odd : Odd n3) (hn5odd : Odd n5)
    (hn6odd : Odd n6) (hn3 : 3 ≤ n3) :
    ∃ y : Word (n3 + n5 + n6), linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y := by
  rcases hn3odd with ⟨k3, hk3⟩
  rcases hn5odd with ⟨k5, hk5⟩
  rcases hn6odd with ⟨k6, hk6⟩
  let a := k3
  let b := k5
  let c := k6 + 1
  let y := linearWitness (n3 := n3) (n5 := n5) (n6 := n6) a b c
  refine ⟨y, ?_⟩
  have ha1 : 1 ≤ a := by
    have : 2 * k3 + 1 ≥ 3 := by omega
    omega
  have ha : a ≤ n3 := by omega
  have hb : b ≤ n5 := by omega
  have hc : c ≤ n6 := by omega
  have hcol : (linearCode n3 n5 n6) ⟨0, by omega⟩ = col3 := by
    simp [linearCode]
    omega
  have ht : y ⟨0, by omega⟩ = true := by
    unfold y
    exact linearWitness_t (n3 := n3) (n5 := n5) (n6 := n6) (a := a) (b := b) (c := c) ha1 ha
  have hw3 : w_i (linearCode n3 n5 n6) 3 y = a :=
    linearWitness_w3 (n3 := n3) (n5 := n5) (n6 := n6) (a := a) (b := b) (c := c) ha
  have hw5 : w_i (linearCode n3 n5 n6) 5 y = b :=
    linearWitness_w5 (n3 := n3) (n5 := n5) (n6 := n6) (a := a) (b := b) (c := c) ha hb
  have hw6 : w_i (linearCode n3 n5 n6) 6 y = c :=
    linearWitness_w6 (n3 := n3) (n5 := n5) (n6 := n6) (a := a) (b := b) (c := c) ha hb hc
  have he0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y =
      dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y := by
    rw [linear_dRow0, linear_dRow1, hw3, hw5, hw6]
    change k3 + k5 + (k6 + 1) = k3 + (n5 - k5) + (n6 - (k6 + 1))
    omega
  have he2 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
      dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := by
    rw [linear_dRow0, linear_dRow2, hw3, hw5, hw6]
    change k3 + k5 + (k6 + 1) ≤ (n3 - k3) + k5 + (n6 - (k6 + 1))
    omega
  have he3 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y ≤
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by
    rw [linear_dRow0, linear_dRow3, hw3, hw5, hw6]
    change k3 + k5 + (k6 + 1) ≤ (n3 - k3) + (n5 - k5) + (k6 + 1)
    omega
  exact linY3_weights_true y ⟨0, by omega⟩ hcol ht he0 he2 he3
end N4Code
