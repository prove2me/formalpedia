-- Prove2me | solution 1 for ProperEqExtensive.L55.lcp_fixpoints
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:13:01.116278+00:00
-- url     : https://prove2.me/submissions/424ec94a-d1bf-4d34-98e7-c0801071ff75

import Mathlib
import Definitions.hex_50.hex_f8.Def_ProperEqExtensive_L55Lcp
import Theorems.hex_af.hex_94.Thm_ProperEqExtensive_L56_almostFP_iff

namespace ProperEqExtensive.L55

open ProperEqExtensive

lemma max_lcp (a b c : ℝ) :
    (b ≤ a ∧ c ≤ a ∧ (a - b) * (a - c) = 0) ↔ ((c ≤ b → a = b) ∧ (b ≤ c → a = c)) := by
  constructor
  · rintro ⟨hb, hc, h⟩
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · rintro ⟨h1, h2⟩
    rcases le_total c b with h | h
    · have := h1 h; subst this; exact ⟨le_refl _, h, by ring⟩
    · have := h2 h; subst this; exact ⟨h, le_refl _, by ring⟩

lemma min_lcp (a b c : ℝ) :
    (a ≤ b ∧ a ≤ c ∧ (b - a) * (c - a) = 0) ↔ ((c ≤ b → a = c) ∧ (b ≤ c → a = b)) := by
  constructor
  · rintro ⟨hb, hc, h⟩
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · rintro ⟨h1, h2⟩
    rcases le_total c b with h | h
    · have := h1 h; subst this; exact ⟨h, le_refl _, by ring⟩
    · have := h2 h; subst this; exact ⟨le_refl _, h, by ring⟩

lemma gate_lcp_iff (inp y : ℕ → ℝ) (i : ℕ) (g : Gate) : g.lcpClause inp y i ↔ g.clause inp y i := by
  cases g with
  | input k => rfl
  | const q => rfl
  | add a b => rfl
  | sub a b => rfl
  | mul a b => rfl
  | max a b => exact max_lcp (y i) (y a) (y b)
  | min a b => exact min_lcp (y i) (y a) (y b)

lemma lcp_iff_clauses (C : Circuit) (inp y : ℕ → ℝ) : C.LcpClauses inp y ↔ C.Clauses inp y := by
  unfold Circuit.LcpClauses Circuit.Clauses
  simp only [gate_lcp_iff]

lemma sumsq_le_zero_iff {n : ℕ} (v w : Fin n → ℝ) :
    ∑ o : Fin n, (v o - w o) ^ 2 ≤ (0 : ℝ) ^ 2 ↔ ∀ o, w o = v o := by
  rw [zero_pow two_ne_zero]
  constructor
  · intro h o
    have h0 : ∑ o : Fin n, (v o - w o) ^ 2 = 0 :=
      le_antisymm h (Finset.sum_nonneg (fun o _ => sq_nonneg _))
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun o _ => sq_nonneg (v o - w o))).1 h0 o
      (Finset.mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  · intro h
    simp [h]

theorem lcp_fixpoints' (C : Circuit) (n : ℕ) (hC : C.HasShape n n) (z : Fin n → ℝ) :
    (∃ y : ℕ → ℝ, C.LcpClauses (Circuit.extend z) y ∧ ∀ o : Fin n, y (C.outs.getD o 0) = z o) ↔
      C.toFun n z = z := by
  have h := L56.almostFP_iff C n hC z 0
  simp only [sumsq_le_zero_iff] at h
  simp only [lcp_iff_clauses]
  rw [h, funext_iff]

end ProperEqExtensive.L55

open ProperEqExtensive in
theorem solution (C : Circuit) (n : ℕ) (hC : C.HasShape n n) (z : Fin n → ℝ) :
    (∃ y : ℕ → ℝ, C.LcpClauses (Circuit.extend z) y ∧ ∀ o : Fin n, y (C.outs.getD o 0) = z o) ↔
      C.toFun n z = z :=
  ProperEqExtensive.L55.lcp_fixpoints' C n hC z
