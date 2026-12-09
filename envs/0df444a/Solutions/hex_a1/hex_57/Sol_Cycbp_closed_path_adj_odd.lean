-- Prove2me | solution 1 for Cycbp.closed_path_adj_odd
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:38:35.870711+00:00
-- url     : https://prove2.me/submissions/faf32a23-1203-40d5-8874-1b73919e31d2

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_9f.hex_dc.Thm_Cycbp_closed_path_adj_mod
import Theorems.hex_2b.hex_db.Thm_Cycbp_IsPathFn_append_closedOdd
import Theorems.hex_8b.hex_36.Thm_Cycbp_zig_closedOdd

namespace Cycbp

universe u

/-- A sub-path `f a, …, f (a + l)` of a path-function. -/
theorem IsPathFn.sub_closedOdd {V : Type u} {G : SimpleGraph V} {n : ℕ} {f : ℕ → V} {x y : V}
    (hf : IsPathFn G n f x y) (a l : ℕ) (h : a + l + 1 ≤ n) :
    IsPathFn G (l + 1) (fun i => f (a + i)) (f a) (f (a + l)) where
  pos := by omega
  start := by simp
  stop := by simp
  adj i hi := by
    have := hf.adj (a + i) (by omega)
    rwa [show a + i + 1 = a + (i + 1) by omega] at this
  inj i j hi hj e := by
    have := hf.inj (a + i) (a + j) (by omega) (by omega) e
    omega

end Cycbp

open Cycbp
universe u

theorem solution {V : Type u} {G : SimpleGraph V} {k m : ℕ} (hk : 4 ≤ k)
    (heven : Even k) (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) {f : ℕ → V} {x y : V}
    (hf : IsPathFn G (m + 1) f x y) (hodd : Odd m) (hm : k ^ 2 ≤ m) : G.Adj x y := by
  obtain ⟨e, he⟩ := heven
  obtain ⟨t, ht⟩ := hodd
  set d := k - 2 with hd
  have hdk : k = d + 2 := by omega
  have hdm := Nat.div_add_mod m d
  set q := m / d
  set r := m % d
  have hrd : r < d := Nat.mod_lt _ (by omega)
  have hP : d * q = 2 * ((e - 1) * q) := by
    rw [show d = 2 * (e - 1) by omega, mul_assoc]
  have hr_odd : r % 2 = 1 := by
    generalize (e - 1) * q = Q at hP
    omega
  set p := r / 2
  have hp : r = 2 * p + 1 := by omega
  set W := e - 1 - p
  have hW : 2 * p + 2 * W = d := by omega
  -- the number of full rounds fits: `q ≥ W + 1`
  have hq : W + 1 ≤ q := by
    by_contra hq
    push Not at hq
    have h1 : d * q ≤ d * W := Nat.mul_le_mul_left d (by omega)
    have h2 : 2 * (d * W) ≤ d * d := by nlinarith
    rw [hdk] at hm
    nlinarith
  obtain ⟨s, hs⟩ : ∃ s, q = W + 1 + s := ⟨q - (W + 1), by omega⟩
  set A := 2 * p + W * d with hA
  have hmA : m = A + (d * (1 + s) + 1) := by
    have : d * q = W * d + d * (1 + s) := by rw [hs]; ring
    omega
  have hds : d ≤ d * (1 + s) := Nat.le_mul_of_pos_right d (by omega)
  -- start: the unit steps `0, 1, …, 2p`
  have h0 := hf.sub_closedOdd 0 (2 * p) (by omega)
  simp only [Nat.zero_add] at h0
  have hinv0 : ∀ i, i < 2 * p + 1 → ∃ l, l ≤ 2 * p + 1 ∧ f i = f l :=
    fun i hi => ⟨i, by omega, rfl⟩
  obtain ⟨g, hg, hginv⟩ := zig_closedOdd hk hcl hf W (2 * p + 1) (2 * p) f h0 hinv0
    (by rw [← hd]; omega)
  rw [← hd] at hg hginv
  -- final jump `f A ~ f m`
  have hadj : G.Adj (f A) (f m) := by
    have hs' := hf.sub_closedOdd A (m - A) (by omega)
    have := closed_path_adj_mod hk hcl hs' (by
      rw [show m - A = 1 + d * (1 + s) by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)])
    rwa [show A + (m - A) = m by omega] at this
  have hnew : ∀ i, i < 2 * p + 1 + 2 * W → g i ≠ f m := by
    intro i hi h
    obtain ⟨l, hl, el⟩ := hginv i hi
    have := hf.inj l m (by omega) (by omega) (el.symm.trans h)
    omega
  have hfin := hg.append_closedOdd hadj hnew
  rw [show 2 * p + 1 + 2 * W + 1 = k by omega] at hfin
  have hne : f 0 ≠ f m := by
    intro h
    have := hf.inj 0 m (by omega) (by omega) h
    omega
  have := hcl _ _ hne hfin.hasKPath
  rw [hf.start] at this
  have hy := hf.stop
  rw [show m + 1 - 1 = m by omega] at hy
  rwa [hy] at this
