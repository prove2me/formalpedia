-- Prove2me | solution 1 for Cycbp.zig_closedOdd
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:38:03.01241+00:00
-- url     : https://prove2.me/submissions/ea420d60-bf10-4fee-b4aa-f56b9e226bed

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Theorems.hex_9f.hex_dc.Thm_Cycbp_closed_path_adj_mod
import Theorems.hex_2b.hex_db.Thm_Cycbp_IsPathFn_append_closedOdd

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

/-- The zig-zag: `j` rounds "up `k−1`, down `1`". -/
theorem solution {V : Type u} {G : SimpleGraph V} {k m : ℕ} (hk : 4 ≤ k)
    (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) {f : ℕ → V} {x y : V}
    (hf : IsPathFn G (m + 1) f x y) :
    ∀ (j n a : ℕ) (g : ℕ → V), IsPathFn G n g (f 0) (f a) →
      (∀ i, i < n → ∃ l, l ≤ a + 1 ∧ g i = f l) → a + j * (k - 2) + 1 ≤ m →
      ∃ g' : ℕ → V, IsPathFn G (n + 2 * j) g' (f 0) (f (a + j * (k - 2))) ∧
        ∀ i, i < n + 2 * j → ∃ l, l ≤ a + j * (k - 2) + 1 ∧ g' i = f l := by
  intro j
  induction j with
  | zero =>
    intro n a g hg hinv _
    exact ⟨g, by simpa using hg, by simpa using hinv⟩
  | succ j ih =>
    intro n a g hg hinv hb
    have e1 : (j + 1) * (k - 2) = (k - 2) + j * (k - 2) := by ring
    rw [e1] at hb ⊢
    rw [show a + ((k - 2) + j * (k - 2)) = (a + (k - 2)) + j * (k - 2) by ring,
      show n + 2 * (j + 1) = (n + 2) + 2 * j by ring]
    have hb' : a + (k - 2) + 1 ≤ m := by
      generalize j * (k - 2) = E at hb
      omega
    -- the jump `f a ~ f (a + (k-2) + 1)`
    have adj1 : G.Adj (f a) (f (a + (k - 2) + 1)) := by
      have hs := hf.sub_closedOdd a (k - 2 + 1) (by omega)
      have := closed_path_adj_mod hk hcl hs (by
        rw [show k - 2 + 1 = 1 + (k - 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)])
      rwa [show a + (k - 2 + 1) = a + (k - 2) + 1 by omega] at this
    have hnew1 : ∀ i, i < n → g i ≠ f (a + (k - 2) + 1) := by
      intro i hi h
      obtain ⟨l, hl, e⟩ := hinv i hi
      have := hf.inj l (a + (k - 2) + 1) (by omega) (by omega) (e.symm.trans h)
      omega
    have hg1 := hg.append_closedOdd adj1 hnew1
    have adj2 : G.Adj (f (a + (k - 2) + 1)) (f (a + (k - 2))) :=
      (hf.adj (a + (k - 2)) (by omega)).symm
    have hnew2 : ∀ i, i < n + 1 →
        (fun i => if i < n then g i else f (a + (k - 2) + 1)) i ≠ f (a + (k - 2)) := by
      intro i hi h
      change (if i < n then g i else f (a + (k - 2) + 1)) = f (a + (k - 2)) at h
      by_cases h1 : i < n
      · rw [if_pos h1] at h
        obtain ⟨l, hl, e⟩ := hinv i h1
        have := hf.inj l (a + (k - 2)) (by omega) (by omega) (e.symm.trans h)
        omega
      · rw [if_neg h1] at h
        have := hf.inj _ _ (by omega) (by omega) h
        omega
    have hg2 := hg1.append_closedOdd adj2 hnew2
    refine ih (n + 2) (a + (k - 2)) _ hg2 ?_ (by omega)
    intro i hi
    change ∃ l, l ≤ a + (k - 2) + 1 ∧ (if i < n + 1 then
      (if i < n then g i else f (a + (k - 2) + 1)) else f (a + (k - 2))) = f l
    by_cases h1 : i < n
    · rw [if_pos (by omega), if_pos h1]
      obtain ⟨l, hl, e⟩ := hinv i h1
      exact ⟨l, by omega, e⟩
    · by_cases h2 : i < n + 1
      · rw [if_pos h2, if_neg h1]
        exact ⟨_, le_refl _, rfl⟩
      · rw [if_neg h2]
        exact ⟨_, by omega, rfl⟩
