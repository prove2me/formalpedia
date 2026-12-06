-- Prove2me | solution 1 for PvsNP.selected_relations_follow_paired_local_predecessors
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:58.358965+00:00
-- url     : https://prove2.me/submissions/33956f03-f9a4-44ab-a9f0-7fb8b296d525

import Mathlib

set_option autoImplicit false

namespace PvsNP.RelationalSlice

/-- A per-time, cross-system relation is certified only on selected pairs of
locations. Pairs can change with the time, and need not cover either tape. -/
theorem dynamic_relational_slice {Left Right Symbol Slot : Type*}
    (parentsLeft : ℕ → Left → Slot → Left)
    (parentsRight : ℕ → Right → Slot → Right)
    (ruleLeft : ℕ → Left → (Slot → Symbol) → Symbol)
    (ruleRight : ℕ → Right → (Slot → Symbol) → Symbol)
    (u : ℕ → Left → Symbol) (v : ℕ → Right → Symbol)
    (uStep : ∀ t a, u (t + 1) a = ruleLeft t a (fun k => u t (parentsLeft t a k)))
    (vStep : ∀ t b, v (t + 1) b = ruleRight t b (fun k => v t (parentsRight t b k)))
    (selected : ℕ → Left → Right → Prop) (relation : ℕ → Symbol → Symbol → Prop)
    (base : ∀ a b, selected 0 a b → relation 0 (u 0 a) (v 0 b))
    (parents : ∀ t a b, selected (t + 1) a b →
      ∀ k, selected t (parentsLeft t a k) (parentsRight t b k))
    (transfer : ∀ t a b, selected (t + 1) a b →
      ∀ x y : Slot → Symbol, (∀ k, relation t (x k) (y k)) →
        relation (t + 1) (ruleLeft t a x) (ruleRight t b y)) :
    ∀ t a b, selected t a b → relation t (u t a) (v t b) := by
  intro t
  induction t with
  | zero => exact base
  | succ t ih =>
    intro a b chosen
    rw [uStep, vStep]
    exact transfer t a b chosen _ _ (fun k => ih _ _ (parents t a b chosen k))

/-- When the local actions agree, equality transfers without choosing
the exact value of any paired input. -/
theorem partial_equality_transfer {Left Right Symbol Slot : Type*}
    (parentsLeft : ℕ → Left → Slot → Left)
    (parentsRight : ℕ → Right → Slot → Right)
    (leftRule : ℕ → Left → (Slot → Symbol) → Symbol)
    (rightRule : ℕ → Right → (Slot → Symbol) → Symbol)
    (u : ℕ → Left → Symbol) (v : ℕ → Right → Symbol)
    (uStep : ∀ t a, u (t + 1) a = leftRule t a (fun k => u t (parentsLeft t a k)))
    (vStep : ∀ t b, v (t + 1) b = rightRule t b (fun k => v t (parentsRight t b k)))
    (selected : ℕ → Left → Right → Prop)
    (base : ∀ a b, selected 0 a b → u 0 a = v 0 b)
    (parents : ∀ t a b, selected (t + 1) a b →
      ∀ k, selected t (parentsLeft t a k) (parentsRight t b k))
    (localEqual : ∀ t a b, selected (t + 1) a b →
      ∀ x : Slot → Symbol, leftRule t a x = rightRule t b x) :
    ∀ t a b, selected t a b → u t a = v t b := by
  apply dynamic_relational_slice parentsLeft parentsRight leftRule rightRule u v uStep vStep
    selected (fun _ x y => x = y) base parents
  intro t a b chosen x y agrees
  rw [funext agrees]
  exact localEqual t a b chosen y

end PvsNP.RelationalSlice

theorem solution {Left Right Symbol Slot : Type}
    (parentsLeft : ℕ → Left → Slot → Left)
    (parentsRight : ℕ → Right → Slot → Right)
    (ruleLeft : ℕ → Left → (Slot → Symbol) → Symbol)
    (ruleRight : ℕ → Right → (Slot → Symbol) → Symbol)
    (u : ℕ → Left → Symbol) (v : ℕ → Right → Symbol)
    (uStep : ∀ t a, u (t + 1) a = ruleLeft t a (fun k => u t (parentsLeft t a k)))
    (vStep : ∀ t b, v (t + 1) b = ruleRight t b (fun k => v t (parentsRight t b k)))
    (selected : ℕ → Left → Right → Prop) (relation : ℕ → Symbol → Symbol → Prop)
    (base : ∀ a b, selected 0 a b → relation 0 (u 0 a) (v 0 b))
    (parents : ∀ t a b, selected (t + 1) a b →
      ∀ k, selected t (parentsLeft t a k) (parentsRight t b k))
    (transfer : ∀ t a b, selected (t + 1) a b →
      ∀ x y : Slot → Symbol, (∀ k, relation t (x k) (y k)) →
        relation (t + 1) (ruleLeft t a x) (ruleRight t b y)) :
    ∀ t a b, selected t a b → relation t (u t a) (v t b) := by
  exact PvsNP.RelationalSlice.dynamic_relational_slice parentsLeft parentsRight ruleLeft
    ruleRight u v uStep vStep selected relation base parents transfer
