-- Prove2me | solution 1 for Dangalchev2026.k2_values
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T10:17:26.070656+00:00
-- url     : https://prove2.me/submissions/c727caea-1f87-4795-9e1e-fd0e119c0a65

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

namespace Dangalchev2026

open SimpleGraph

/-- `Dk H k u v`: `v` is within `k` steps of `u` (decidable, so the kernel can evaluate it). -/
def Dk {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    ℕ → W → W → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v => Dk H k u v || decide (∃ w, Dk H k u w = true ∧ H.Adj w v)

theorem Dk_iff {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (k : ℕ) (u v : W) : Dk H k u v = true ↔ H.edist u v ≤ k := by
  induction k generalizing v with
  | zero => simp [Dk, edist_eq_zero_iff]
  | succ k ih =>
    simp only [Dk, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨w, hw, hadj⟩)
      · exact h.trans (by norm_cast; omega)
      · calc H.edist u v ≤ H.edist u w + H.edist w v := H.edist_triangle
          _ ≤ k + 1 := add_le_add hw (edist_eq_one_iff_adj.2 hadj).le
    · intro h
      by_cases h' : H.edist u v ≤ k
      · exact Or.inl h'
      · right
        have hne : H.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
        obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
        have e : H.edist u v = ((k + 1 : ℕ) : ℕ∞) :=
          le_antisymm h (by push_cast; exact Order.add_one_le_of_lt (not_le.1 h'))
        have hlen : p.length = k + 1 := by exact_mod_cast hp.trans e
        have hnil : ¬ p.Nil := by simp [← Walk.length_eq_zero_iff, hlen]
        refine ⟨p.penultimate, ?_, p.adj_penultimate hnil⟩
        have := edist_le p.dropLast
        simp [hlen] at this
        exact this

/-- `scan H u v n k`: `2^{-d}` for the least `d ∈ [k, k + n)` with `Dk H d u v`, else `0`. -/
def scan {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (u v : W) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | n + 1, k => if Dk H k u v then (1 / 2 : ℚ) ^ k else scan H u v n (k + 1)

/-- The closeness of `H` computed by breadth-first search. -/
def Cl {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] : ℚ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, scan H i j (Fintype.card W) 0

theorem Cl_eq {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    closeness H = Cl H := by
  unfold closeness Cl
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have key : ∀ n k : ℕ, (∀ j < k, ¬ H.edist u v ≤ j) →
      (H.edist u v = ⊤ ∨ H.edist u v < ((k + n : ℕ) : ℕ∞)) →
      weight (H.edist u v) = scan H u v n k := by
    intro n
    induction n with
    | zero =>
      intro k hk h
      rcases h with h | h
      · simp [weight, h, scan]
      · exfalso
        cases k with
        | zero => simp at h
        | succ j =>
          refine hk j (Nat.lt_succ_self j) ((ENat.lt_add_one_iff (ENat.natCast_ne_top j)).1 ?_)
          simpa using h
    | succ n ih =>
      intro k hk h
      by_cases hD : Dk H k u v = true
      · have h1 := (Dk_iff H k u v).1 hD
        have : H.edist u v = k := by
          refine le_antisymm h1 ?_
          cases k with
          | zero => simp
          | succ j =>
            push_cast
            exact Order.add_one_le_of_lt (not_le.1 (hk j (Nat.lt_succ_self j)))
        simp [scan, hD, weight, this]
      · simp only [scan, hD]
        refine ih (k + 1) (fun j hj => ?_) (by rwa [show k + 1 + n = k + (n + 1) by omega])
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hk j hj
        · exact fun h' => hD ((Dk_iff H _ u v).2 h')
  refine key _ 0 (by simp) ?_
  by_cases hne : H.edist u v = ⊤
  · exact Or.inl hne
  · right
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    calc H.edist u v ≤ p.bypass.length := edist_le _
      _ < ((0 + Fintype.card W : ℕ) : ℕ∞) := by
        exact_mod_cast (by simpa using p.bypass_isPath.length_lt)

end Dangalchev2026

open Dangalchev2026 SimpleGraph in
theorem solution :
    closeness (compPrism (⊤ : SimpleGraph (Fin 2))) = 17 / 4 ∧
    residual (compPrism (⊤ : SimpleGraph (Fin 2))) = ((2 : ℚ) : WithTop ℚ) ∧
    additional (compPrism (⊤ : SimpleGraph (Fin 2))) = ((5 : ℚ) : WithBot ℚ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Cl_eq]; decide +kernel
  · simp only [Dangalchev2026.residual, Cl_eq]; decide +kernel
  · simp only [Dangalchev2026.additional, Cl_eq]; decide +kernel
