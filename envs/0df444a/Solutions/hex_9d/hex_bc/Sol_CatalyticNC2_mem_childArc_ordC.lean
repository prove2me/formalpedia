-- Prove2me | solution 1 for CatalyticNC2.mem_childArc_ordC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:54:41.769257+00:00
-- url     : https://prove2.me/submissions/ab75aa2e-4797-476a-93ae-85e6dd45a788

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC
import Theorems.hex_6d.hex_90.Thm_CatalyticNC2_ordC_rankC
import Theorems.hex_6a.hex_d6.Thm_CatalyticNC2_rankC_ordC
open CatalyticNC2

namespace CatalyticNC2.Sol_mem_childArc_ordC

theorem pow_facts (j : ℕ) : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) ∧ 1 ≤ 2 ^ (j + 1) :=
  ⟨by rw [pow_succ 2 (j + 1)]; ring, Nat.one_le_two_pow⟩

theorem mod_arith1 {N s i : ℕ} (hs : s < N) (hi : i < N) :
    ((s + i) % N + N - s) % N = i := by
  by_cases h : s + i < N
  · rw [Nat.mod_eq_of_lt h, show s + i + N - s = i + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · have : (s + i) % N = s + i - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this, show s + i - N + N - s = i by omega, Nat.mod_eq_of_lt hi]

theorem mod_arith2 {N s r : ℕ} (hs : s < N) (hr : r < N) :
    (s + (r + N - s) % N) % N = r := by
  by_cases h : s ≤ r
  · rw [show r + N - s = (r - s) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show r - s < N by omega), show s + (r - s) = r by omega, Nat.mod_eq_of_lt hr]
  · rw [Nat.mod_eq_of_lt (show r + N - s < N by omega),
      show s + (r + N - s) = r + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

end CatalyticNC2.Sol_mem_childArc_ordC

open CatalyticNC2.Sol_mem_childArc_ordC in
theorem solution (w : ℕ) (hw : 0 < w) (j : ℕ) (X : Finset (Fin w))
    (hX : InLevel (j + 2) X) (q : ℕ) (x : Fin w) :
    x ∈ childArc (ordC w hw X) X.card (2 ^ (j + 1) - 1) q ↔
      x ∈ X ∧ (rankC X x + X.card - (q + 1) % X.card) % X.card < 2 ^ (j + 1) - 1 := by
  obtain ⟨hp, hp1⟩ := pow_facts j
  have hc := hX.1
  have hN : 0 < X.card := by omega
  have hs : (q + 1) % X.card < X.card := Nat.mod_lt _ hN
  unfold childArc
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hmem, hrk⟩ := rankC_ordC w hw j X hX ((q + 1 + i) % X.card) (Nat.mod_lt _ hN)
    refine ⟨hmem, ?_⟩
    rw [hrk, ← Nat.mod_add_mod, mod_arith1 hs (by omega)]
    exact hi
  · rintro ⟨hx, hlt⟩
    obtain ⟨hr, hord, -⟩ := ordC_rankC w hw j X hX x hx
    refine ⟨_, hlt, ?_⟩
    rw [← Nat.mod_add_mod, mod_arith2 hs hr]
    exact hord
