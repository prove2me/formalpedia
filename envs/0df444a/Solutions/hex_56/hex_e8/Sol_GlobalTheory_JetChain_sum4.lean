-- Prove2me | solution 1 for GlobalTheory.JetChain.sum4
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:45:06.399305+00:00
-- url     : https://prove2.me/submissions/a2701c8c-aaaa-4fe2-9a14-0534b0c943b0

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Defs

open scoped BigOperators

set_option autoImplicit false

theorem solution {A B C E M : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    [AddCommMonoid M] (f : A → B → C → E → M) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ b, ∑ a, f a b c e := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ e, f a b c e) = ∑ c, ∑ a, ∑ b, ∑ e, f a b c e :=
      Finset.sum_comm_cycle
    _ = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e :=
      Finset.sum_congr rfl fun c _ => Finset.sum_comm_cycle
    _ = ∑ c, ∑ e, ∑ b, ∑ a, f a b c e :=
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => Finset.sum_comm
