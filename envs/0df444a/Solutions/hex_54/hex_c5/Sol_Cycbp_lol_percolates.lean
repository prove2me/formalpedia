-- Prove2me | solution 1 for Cycbp.lol_percolates
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:09:45.435524+00:00
-- url     : https://prove2.me/submissions/c7af265c-e16c-428f-a7e1-46d0b86b6ab7

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_93.hex_e7.Thm_Cycbp_chord_step
import Theorems.hex_7d.hex_30.Thm_Cycbp_step_top_of_square

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

@[simp] theorem proc_zero (k : ℕ) (G : SimpleGraph V) : proc k G 0 = G := rfl

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lollipop_adj {k : ℕ} {x y : Fin k} :
    (lollipop k).Adj x y ↔
      (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0)) :=
  Iff.rfl

section Cycle

variable {k : ℕ}

theorem rot_val (hk : 0 < k) (s : ℕ) : (rot hk s).val = s % k := rfl

theorem rot_of_lt (hk : 0 < k) {s : ℕ} (hs : s < k) : (rot hk s).val = s := Nat.mod_eq_of_lt hs

theorem rot_mod (hk : 0 < k) (s : ℕ) : rot hk (s % k) = rot hk s := by
  ext; simp [rot_val]

end Cycle

/-- Round 1 closes the cycle: `p_k p_1` (values `k-1`, `0`) is an edge of `G_1`, via the path
`p_k, p_{k-1}, …, p_1`. -/
theorem lol_round1_closes {k : ℕ} (hk5 : 5 ≤ k) :
    (step k (lollipop k)).Adj ⟨k - 1, by omega⟩ ⟨0, by omega⟩ := by
  refine Or.inr ⟨fun h => by have := congrArg Fin.val h; simp only at this; omega, ?_⟩
  refine IsPathFn.hasKPath (f := fun t => ⟨k - 1 - t, by omega⟩) ⟨by omega, rfl, ?_, ?_, ?_⟩
  · ext; simp only; omega
  · intro t ht; rw [lollipop_adj]; simp only; omega
  · intro i j hi hj h; have := congrArg Fin.val h; simp only at this; omega

theorem lol_cyc {k : ℕ} (hk5 : 5 ≤ k) : Cyc (by omega) (proc k (lollipop k) 1) := by
  have hk : 0 < k := by omega
  intro s
  rw [proc_succ, proc_zero, ← rot_mod hk s, ← rot_mod hk (s + 1)]
  have hs := Nat.mod_lt s hk
  rcases (by omega : s % k + 1 < k ∨ s % k = k - 1) with h | h
  · have e : (s + 1) % k = s % k + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt h]
    apply le_step
    rw [lollipop_adj, rot_val, rot_val, Nat.mod_mod, Nat.mod_mod, e]
    omega
  · have e : (s + 1) % k = 0 := by
      rw [Nat.add_mod, h, Nat.mod_eq_of_lt (show 1 < k by omega), show k - 1 + 1 = k by omega,
        Nat.mod_self]
    have h1 : rot hk (s % k) = ⟨k - 1, by omega⟩ := by ext; rw [rot_val, Nat.mod_mod, h]
    have h2 : rot hk ((s + 1) % k) = ⟨0, by omega⟩ := by ext; rw [rot_val, Nat.mod_mod, e]
    rw [h1, h2]
    exact lol_round1_closes hk5

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- **⟨L_k⟩ = K_k** (every odd `k ≥ 5`; in fact every `k ≥ 5`): `G_{k+1}` is complete. -/
theorem solution {k : ℕ} (hk5 : 5 ≤ k) : proc k (lollipop k) (k + 1) = ⊤ := by
  have hk : 0 < k := by omega
  have hcyc : ∀ t, Cyc hk (proc k (lollipop k) (1 + t)) := fun t s =>
    proc_mono k _ (by omega : 1 ≤ 1 + t) (lol_cyc hk5 s)
  -- the chord `t, t+2` is present after `1 + t` rounds
  have hch : ∀ t, Chord hk (proc k (lollipop k) (1 + t)) t := by
    intro t
    induction t with
    | zero =>
      apply le_step
      rw [lollipop_adj, rot_of_lt hk (by omega), rot_of_lt hk (by omega)]
      omega
    | succ t ih =>
      rw [show 1 + (t + 1) = (1 + t) + 1 by omega, proc_succ]
      exact chord_step hk5 (hcyc t) ih
  have hsq : ∀ s, Chord hk (proc k (lollipop k) k) s := by
    intro s
    have hs := Nat.mod_lt s hk
    have h := proc_mono k _ (by omega : 1 + s % k ≤ k) (hch (s % k))
    have e2 : rot hk (s % k + 2) = rot hk (s + 2) := by
      ext; simp only [rot_val, Nat.mod_add_mod]
    unfold Chord at h ⊢
    rw [rot_mod, e2] at h
    exact h
  rw [proc_succ]
  have hc := hcyc (k - 1)
  rw [show 1 + (k - 1) = k by omega] at hc
  exact step_top_of_square hk5 hc hsq
