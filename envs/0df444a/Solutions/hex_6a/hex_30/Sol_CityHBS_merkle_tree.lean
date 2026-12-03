-- Prove2me | solution 1 for CityHBS.merkle_tree
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T02:16:12.90034+00:00
-- url     : https://prove2.me/submissions/aa78ac87-3243-4687-90cd-ae075f0b26a3

import Mathlib
import Definitions.hex_a2.hex_d7.Def_CityHBS

namespace CityHBS

variable {Y : Type} (h : Y → Y → Y)

lemma root_succ (d : ℕ) (L : Leaf (d + 1) → Y) (b : Bool) :
    root h (d + 1) L = if b then h (root h d fun p => L (Fin.cons (!b) p))
        (root h d fun p => L (Fin.cons b p))
      else h (root h d fun p => L (Fin.cons b p)) (root h d fun p => L (Fin.cons (!b) p)) := by
  cases b <;> rfl

lemma climb_auth : ∀ (d : ℕ) (L : Leaf d → Y) (j : Leaf d),
    climb h d (L j) j (authPath h d L j) = root h d L
  | 0, L, j => by
    simp only [climb, root]; congr 1; funext i; exact i.elim0
  | d + 1, L, j => by
    have ih := climb_auth d (fun p => L (Fin.cons (j 0) p)) (Fin.tail j)
    simp only [Fin.cons_self_tail] at ih
    simp only [climb, authPath, Fin.cons_zero, Fin.tail_cons]
    rw [ih, root_succ h d L (j 0)]

lemma extract_spec [DecidableEq Y] : ∀ (d : ℕ) (L : Leaf d → Y) (v : Y) (j : Leaf d)
    (s : Fin d → Y), climb h d v j s = root h d L → v ≠ L j →
      ∃ a b, extract h d L v j s = some (a, b) ∧ a ≠ b ∧ h a.1 a.2 = h b.1 b.2
  | 0, L, v, j, s, hc, hv => by
    exfalso; apply hv
    simp only [climb, root] at hc; rw [hc]; congr 1; funext i; exact i.elim0
  | d + 1, L, v, j, s, hc, hv => by
    simp only [extract]
    set r := climb h d v (Fin.tail j) (Fin.tail s)
    set sub : Leaf d → Y := fun p => L (Fin.cons (j 0) p)
    set sib := root h d fun p => L (Fin.cons (!(j 0)) p)
    have hca : h (if j 0 = true then (s 0, r) else (r, s 0)).1
        (if j 0 = true then (s 0, r) else (r, s 0)).2 = climb h (d + 1) v j s := by
      simp only [climb]; split_ifs <;> rfl
    have hcb : h (if j 0 = true then (sib, root h d sub) else (root h d sub, sib)).1
        (if j 0 = true then (sib, root h d sub) else (root h d sub, sib)).2 =
        root h (d + 1) L := by
      rw [root_succ h d L (j 0)]; split_ifs <;> rfl
    by_cases hne : (if j 0 = true then (s 0, r) else (r, s 0)) ≠
        (if j 0 = true then (sib, root h d sub) else (root h d sub, sib))
    · rw [if_pos hne]; exact ⟨_, _, rfl, hne, by rw [hca, hcb, hc]⟩
    · rw [if_neg hne]; push_neg at hne
      apply extract_spec d sub v (Fin.tail j) (Fin.tail s)
      · by_cases hj : j 0 = true
        · simp only [hj, if_true, Prod.mk.injEq] at hne; exact hne.2
        · simp only [Bool.not_eq_true] at hj
          simp only [hj, Bool.false_eq_true, if_false, Prod.mk.injEq] at hne; exact hne.1
      · intro e; apply hv; rw [e]; simp only [sub, Fin.cons_self_tail]

theorem merkle_tree' [DecidableEq Y] (d : ℕ) (L : Leaf d → Y) :
    (∀ j, climb h d (L j) j (authPath h d L j) = root h d L) ∧
    (∀ (v : Y) (j : Leaf d) (s : Fin d → Y), climb h d v j s = root h d L → v ≠ L j →
      ∃ a b, extract h d L v j s = some (a, b) ∧ a ≠ b ∧ h a.1 a.2 = h b.1 b.2) :=
  ⟨climb_auth h d L, extract_spec h d L⟩

end CityHBS

theorem solution {Y : Type} [DecidableEq Y] (h : Y → Y → Y) (d : ℕ) (L : CityHBS.Leaf d → Y) :
    (∀ j, CityHBS.climb h d (L j) j (CityHBS.authPath h d L j) = CityHBS.root h d L) ∧
    (∀ (v : Y) (j : CityHBS.Leaf d) (s : Fin d → Y), CityHBS.climb h d v j s = CityHBS.root h d L → v ≠ L j →
      ∃ a b, CityHBS.extract h d L v j s = some (a, b) ∧ a ≠ b ∧ h a.1 a.2 = h b.1 b.2) :=
  CityHBS.merkle_tree' h d L
