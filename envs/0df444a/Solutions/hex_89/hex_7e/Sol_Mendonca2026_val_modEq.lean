-- Prove2me | solution 1 for Mendonca2026.val_modEq
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:48:38.908745+00:00
-- url     : https://prove2.me/submissions/3557f2f0-9bd6-47aa-9659-c3f8b4c191a1

import Mathlib
import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Mendonca2026

namespace Mendonca2026

lemma inf_coe_spec (m : Multiset ℕ) (hm : m ≠ 0) :
    ∃ x ∈ m, (m.map (fun c => ((c : ℕ) : WithTop ℕ))).inf = (x : WithTop ℕ) ∧ ∀ y ∈ m, x ≤ y := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl hm
  | cons a m ih =>
    by_cases h0 : m = 0
    · subst h0; exact ⟨a, by simp, by simp, by simp⟩
    · obtain ⟨x, hx, hinf, hle⟩ := ih h0
      rcases le_total a x with hax | hxa
      · refine ⟨a, Multiset.mem_cons_self _ _, ?_, ?_⟩
        · simp only [Multiset.map_cons, Multiset.inf_cons, hinf]
          exact inf_eq_left.2 (by exact_mod_cast hax)
        · intro y hy; rcases Multiset.mem_cons.1 hy with rfl | hy
          · exact le_rfl
          · exact hax.trans (hle y hy)
      · refine ⟨x, Multiset.mem_cons_of_mem hx, ?_, ?_⟩
        · simp only [Multiset.map_cons, Multiset.inf_cons, hinf]
          exact inf_eq_right.2 (by exact_mod_cast hxa)
        · intro y hy; rcases Multiset.mem_cons.1 hy with rfl | hy
          · exact hxa
          · exact hle y hy

/-- The `min` value is the value of some child, and is at most every child value. -/
lemma min_spec (m : Multiset ℕ) (hm : m ≠ 0) :
    ∃ x ∈ m, ((m.map (fun c => ((c : ℕ) : WithTop ℕ))).inf).untopD 0 = x ∧ ∀ y ∈ m, x ≤ y := by
  obtain ⟨x, hx, hinf, hle⟩ := inf_coe_spec m hm
  exact ⟨x, hx, by rw [hinf]; rfl, hle⟩


lemma val_plus (q n : ℕ) (s : Sym (Cls q n) q) :
    val q (n + 1) (Op.plus, s) = (s.1.map (val q n)).sum := rfl

lemma val_min (q n : ℕ) (s : Sym (Cls q n) q) :
    val q (n + 1) (Op.min, s) =
      ((s.1.map (fun c => ((val q n c : ℕ) : WithTop ℕ))).inf).untopD 0 := rfl

lemma val_map_ne_zero (q n : ℕ) (hq : 1 ≤ q) (s : Sym (Cls q n) q) : s.1.map (val q n) ≠ 0 := by
  intro h
  have := congrArg Multiset.card h
  simp at this; omega

/-- The value of a `min` vertex is the value of one of its children, and is at most every child
value. -/
lemma val_min_spec (q n : ℕ) (hq : 1 ≤ q) (s : Sym (Cls q n) q) :
    ∃ c ∈ s.1, val q (n + 1) (Op.min, s) = val q n c ∧
      ∀ d ∈ s.1, val q n c ≤ val q n d := by
  obtain ⟨x, hx, hval, hle⟩ := min_spec _ (val_map_ne_zero q n hq s)
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
  refine ⟨c, hc, ?_, fun d hd => hle _ (Multiset.mem_map_of_mem _ hd)⟩
  rw [val_min]; simpa [Multiset.map_map, Function.comp_def] using hval

lemma sum_modEq_card (k : ℕ) (m : Multiset ℕ) (h : ∀ x ∈ m, x ≡ 1 [MOD k]) :
    m.sum ≡ m.card [MOD k] := by
  induction m using Multiset.induction_on with
  | empty => simp; rfl
  | cons a m ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons]
    rw [add_comm (Multiset.card m) 1]
    exact (h a (Multiset.mem_cons_self _ _)).add (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem val_modEq_arch (q N : ℕ) (hq : 1 ≤ q) (c : Cls q N) : val q N c ≡ 1 [MOD q - 1] := by
  induction N with
  | zero => rfl
  | succ n ih =>
    obtain ⟨op, s⟩ := c
    cases op with
    | plus =>
      rw [val_plus]
      have h1 := sum_modEq_card (q - 1) (s.1.map (val q n))
        (fun x hx => by obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx; exact ih c)
      have hcard : (s.1.map (val q n)).card = q := by simp
      rw [hcard] at h1
      refine h1.trans ?_
      have : q = (q - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact Nat.add_modEq_left
    | min =>
      obtain ⟨c, -, hc, -⟩ := val_min_spec q n hq s
      rw [hc]; exact ih c

end Mendonca2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Mendonca2026 in
theorem solution (q N : ℕ) (hq : 1 ≤ q) (c : Cls q N) : val q N c ≡ 1 [MOD q - 1] := by
  apply Mendonca2026.val_modEq_arch <;> assumption
