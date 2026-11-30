-- Prove2me | solution 1 for Montgomery.k_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:33:22.84295+00:00
-- url     : https://prove2.me/submissions/4e4d43d8-c42b-48f2-92bf-22b22fc4d69d

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_ba.hex_39.Thm_Montgomery_k_empty
public import Theorems.hex_b1.hex_98.Thm_Montgomery_mul_k_erase_le

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (hδ : δ * r ≤ 1 / 2) (hn : 0 < n)
    (I : Finset (Fin r)) : 0 < k G part I := by
  induction I using Finset.induction_on with
  | empty => simp [k_empty]
  | insert i I hi ih =>
    have h := mul_k_erase_le hD hδ (insert i I) (mem_insert_self i I)
    rw [erase_insert hi] at h
    have h1 : (0 : ℝ) < n * k G part I :=
      mul_pos (by exact_mod_cast hn) (by exact_mod_cast ih)
    have h2 : (0 : ℝ) < (1 + 2 * δ * r) * k G part (insert i I) := h1.trans_le h
    have h3 : (0 : ℝ) < k G part (insert i I) := by
      by_contra hc
      push Not at hc
      have : (k G part (insert i I) : ℝ) = 0 := le_antisymm hc (Nat.cast_nonneg _)
      rw [this, mul_zero] at h2
      exact lt_irrefl _ h2
    exact_mod_cast h3
end Montgomery
