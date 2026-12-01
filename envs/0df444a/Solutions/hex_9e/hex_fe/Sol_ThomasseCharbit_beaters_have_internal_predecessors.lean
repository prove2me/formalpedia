-- Prove2me | solution 1 for ThomasseCharbit.beaters_have_internal_predecessors
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-01T06:06:24.495267+00:00
-- url     : https://prove2.me/submissions/83e721ba-e894-485e-b8e3-88febd7751cc

import Mathlib

set_option autoImplicit false

theorem solution {V : Type*} [Fintype V] [Nonempty V] (arc : V → V → Prop)
    [DecidableRel arc] (d : ℕ) (size : Fintype.card V ≤ 3 * d)
    (opposed : ∀ a b, arc a b → ¬arc b a)
    (noTriangle : ∀ a b c, arc a b → arc b c → ¬arc c a)
    (degree : ∀ v, d ≤ (Finset.univ.filter (fun u => arc u v)).card) :
    ∃ v, d ≤ (Finset.univ.filter (arc v)).card ∧
      ∀ u, arc u v → ∃ w, arc w v ∧ arc w u := by
  classical
  let beaters (v : V) := Finset.univ.filter (fun u => arc u v)
  let beaten (v : V) := Finset.univ.filter (arc v)
  change ∀ v, d ≤ (beaters v).card at degree
  have totals : (∑ v, (beaters v).card) = ∑ v, (beaten v).card := by
    simp only [beaters, beaten, Finset.card_filter]
    rw [Finset.sum_comm]
  obtain ⟨v, hv⟩ : ∃ v, d ≤ (beaten v).card := by
    by_contra! low
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun v _ => (low v).trans_le (degree v))
    omega
  refine ⟨v,hv,?_⟩
  intro u uv
  by_contra! source
  let A := beaters u
  let B := beaters v
  let C := beaten v
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w ha hb
    exact source w (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have ac : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro w ha hc
    exact noTriangle u v w uv (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp ha).2
  have bc : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro w hb hc
    exact opposed w v (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
  have abc : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨ac,bc⟩
  have loop : ¬arc v v := fun h => opposed v v h h
  have outside : v ∉ A ∪ B ∪ C := by
    simpa [A,B,C,beaters,beaten,loop] using (opposed u v uv)
  have bound := Finset.card_le_univ (insert v (A ∪ B ∪ C))
  rw [Finset.card_insert_of_notMem outside, Finset.card_union_of_disjoint abc,
    Finset.card_union_of_disjoint ab] at bound
  have au : d ≤ A.card := degree u
  have bv : d ≤ B.card := degree v
  have cv : d ≤ C.card := hv
  omega
