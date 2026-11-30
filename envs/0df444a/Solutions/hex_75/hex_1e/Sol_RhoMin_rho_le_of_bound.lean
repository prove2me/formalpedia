-- Prove2me | solution 1 for RhoMin.rho_le_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T12:28:01.88905+00:00
-- url     : https://prove2.me/submissions/df594c2f-93af-40b5-8d0a-f7da9abf4c2b

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Theorems.hex_eb.hex_39.Thm_RhoMin_alt_to_arc
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold

namespace RhoMin

variable {V : Type*} [DecidableEq V]

set_option linter.unusedSectionVars false

variable {A : V → V → Prop}

theorem walk_cons_iff (x : V) (l : List V) :
    Walk A (x :: l) ↔ Walk A l ∧ ∀ y ∈ l.head?, A x y := by
  cases l with
  | nil => simp [Walk]
  | cons y l => simp [Walk, and_comm]

theorem walk_append : ∀ (l₁ l₂ : List V), Walk A (l₁ ++ l₂) ↔
    Walk A l₁ ∧ Walk A l₂ ∧ ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, A x y
  | [], l₂ => by simp [Walk]
  | [x], l₂ => by
    rw [List.singleton_append, walk_cons_iff]; simp [Walk]
  | x :: y :: l, l₂ => by
    have ih := walk_append (y :: l) l₂
    show (A x y ∧ Walk A ((y :: l) ++ l₂)) ↔ (A x y ∧ Walk A (y :: l)) ∧ Walk A l₂ ∧
      ∀ a ∈ (x :: y :: l).getLast?, ∀ b ∈ l₂.head?, A a b
    rw [ih, List.getLast?_cons_cons]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
end RhoMin

namespace RhoMin

variable {n : ℕ}

/-- Some PC path has exactly `rho σ` vertices. -/
theorem exists_rho (σ : Equiv.Perm (Fin n)) : ∃ l, IsPC σ l ∧ l.length = rho σ :=
  Nat.findGreatest_spec (P := fun k => ∃ l, IsPC σ l ∧ l.length = k) (Nat.zero_le n)
    ⟨[], ⟨List.nodup_nil, false, trivial⟩, rfl⟩
end RhoMin

namespace RhoMin

theorem walk_reverse {A : ℕ → ℕ → Prop} : ∀ l : List ℕ, Walk A l → Walk (fun u v => A v u) l.reverse
  | [], _ => by simp [Walk]
  | [x], _ => by simp [Walk]
  | x :: y :: l, h => by
    have ih := walk_reverse (y :: l) h.2
    rw [List.reverse_cons, walk_append]
    refine ⟨ih, by simp [Walk], ?_⟩
    intro u hu v hv
    simp only [List.reverse_cons, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.mem_def, Option.some.injEq, List.head?_cons] at hu hv
    subst hu; subst hv; exact h.1
end RhoMin

open RhoMin
variable {n : ℕ}

theorem solution (σ : Equiv.Perm (Fin n)) (f : ℕ → ℕ) (hf : ∀ i : Fin n, (σ i).val = f i.val)
    (hpar : ∀ u, f u % 2 = u % 2) {B : ℕ} (hB : BoundR (Arc f) (Finset.range n) B) : rho σ ≤ B := by
  obtain ⟨l, ⟨hnd, c, halt⟩, hlen⟩ := exists_rho σ
  rw [← hlen]
  rcases l with _ | ⟨x, l⟩
  · simp
  have hnd' : ((x :: l).map Fin.val).Nodup := hnd.map Fin.val_injective
  have hin : ∀ u ∈ (x :: l).map Fin.val, u ∈ Finset.range n := by
    intro u hu; simp only [List.mem_map] at hu; obtain ⟨y, _, rfl⟩ := hu; simp
  have h := alt_to_arc σ f hf hpar l x c halt
  by_cases hc : c = decide (x.val % 2 = 1)
  · have := hB _ hnd' (h.1 hc) hin
    simpa using this
  · have hc' : c = !decide (x.val % 2 = 1) := by cases c <;> simp_all
    have hw := walk_reverse _ (h.2 hc')
    have := hB _ (List.nodup_reverse.2 hnd') hw (fun u hu => hin u (List.mem_reverse.1 hu))
    simpa using this
