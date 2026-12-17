-- Prove2me | solution 1 for Mendonca2026.root_plus
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:51:48.568923+00:00
-- url     : https://prove2.me/submissions/c96d1a8f-a86f-4704-ba68-53c62665162b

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

theorem val_bounds (q N : ℕ) (hq : 1 ≤ q) (c : Cls q N) : 1 ≤ val q N c ∧ val q N c ≤ q ^ N := by
  induction N with
  | zero => exact ⟨le_rfl, by simp [val]⟩
  | succ n ih =>
    obtain ⟨op, s⟩ := c
    have hcard : (s.1.map (val q n)).card = q := by simp
    cases op with
    | plus =>
      rw [val_plus]
      refine ⟨?_, ?_⟩
      · have := Multiset.card_nsmul_le_sum (s := s.1.map (val q n)) (a := 1)
          (fun x hx => by obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx; exact (ih c).1)
        rw [hcard, smul_eq_mul, mul_one] at this; omega
      · have := Multiset.sum_le_card_nsmul (s.1.map (val q n)) (q ^ n)
          (fun x hx => by obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx; exact (ih c).2)
        rw [hcard, smul_eq_mul] at this; rw [pow_succ]; linarith
    | min =>
      obtain ⟨c, -, hc, -⟩ := val_min_spec q n hq s
      rw [hc]
      refine ⟨(ih c).1, (ih c).2.trans ?_⟩
      exact Nat.pow_le_pow_right hq (Nat.le_succ n)

theorem root_plus_arch (q N j : ℕ) (hq : 2 ≤ q) (hj : 1 ≤ j) (hjN : j < q ^ N) (op : Op)
    (s : Sym (Cls q N) q) (h : val q (N + 1) (op, s) + (q - 1) * j = q ^ (N + 1)) :
    op = Op.plus := by
  cases op with
  | plus => rfl
  | min =>
    exfalso
    obtain ⟨c, -, hc, -⟩ := val_min_spec q N (by omega) s
    have hb := (val_bounds q N (by omega) c).2
    rw [hc] at h
    have h1 : (q - 1) * j < (q - 1) * q ^ N := Nat.mul_lt_mul_of_pos_left hjN (by omega)
    have h2 : q ^ (N + 1) = (q - 1) * q ^ N + q ^ N := by
      rw [pow_succ]; zify [show 1 ≤ q by omega]; ring
    have := hj
    omega

end Mendonca2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Mendonca2026 in
theorem solution (q N j : ℕ) (hq : 2 ≤ q) (hj : 1 ≤ j) (hjN : j < q ^ N) (op : Op)
    (s : Sym (Cls q N) q) (h : val q (N + 1) (op, s) + (q - 1) * j = q ^ (N + 1)) :
    op = Op.plus := by
  apply Mendonca2026.root_plus_arch <;> assumption
