-- Prove2me | solution 1 for ConsiderThenChoose.products_eq_iUnion
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:51:40.656361+00:00
-- url     : https://prove2.me/submissions/b3d6427b-ff06-4766-b20a-fd1ce0680950

import Definitions.hex_62.hex_80.Def_ConsiderThenChoose_stateSpace

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 4000000

namespace ConsiderThenChoose

private lemma broad_component_covered {N K : ℕ} (C : Fin K → Finset (Fin N))
    (S S' : Finset (Fin N)) (T T' : Finset (Fin K))
    (hc : IsComponent C S T S' T') (hT : T'.Nonempty)
    (p : Fin N) (hp : p ∈ S') : ∃ u ∈ T', p ∈ C u := by
  classical
  obtain ⟨t, ht⟩ := hT
  let vp : vtx S' T' := ⟨Sum.inl p, by simp [vtx, hp]⟩
  let vt : vtx S' T' := ⟨Sum.inr t, by simp [vtx, ht]⟩
  letI : Nontrivial (vtx S' T') := ⟨⟨vp, vt, by
    intro he
    have he' := congrArg Subtype.val he
    simp [vp, vt] at he'⟩⟩
  obtain ⟨v, hv⟩ := hc.2.2.1.preconnected.exists_adj_of_nontrivial vp
  rcases v with ⟨v, hvm⟩
  cases v with
  | inl q => simpa [SimpleGraph.induce_adj, vp, bipGraph, SimpleGraph.fromRel_adj] using hv
  | inr u =>
    refine ⟨u, ?_, ?_⟩
    · simpa [vtx] using hvm
    · simpa [SimpleGraph.induce_adj, vp, bipGraph, SimpleGraph.fromRel_adj] using hv

private lemma broad_component_closed {N K : ℕ} (C : Fin K → Finset (Fin N))
    (S S' : Finset (Fin N)) (T T' : Finset (Fin K))
    (hc : IsComponent C S T S' T')
    (p : Fin N) (hp : p ∈ S) (u : Fin K) (hu : u ∈ T') (hpu : p ∈ C u) :
    p ∈ S' := by
  have h := hc.2.2.2 (Sum.inr u) (by simp [vtx, hu])
    (Sum.inl p) (by simp [vtx, hp]) (by simp [bipGraph, SimpleGraph.fromRel_adj, hpu])
  simpa [vtx] using h

private lemma broad_state_invariant {N K : ℕ} (C : Fin K → Finset (Fin N))
    (x : Finset (Fin N) × Finset (Fin K)) (hx : InStateSpace C x) :
    ∀ p : Fin N, p ∈ x.1 ↔ (∃ q ∈ x.1, q ≤ p) ∧ ∃ u ∈ x.2, p ∈ C u := by
  classical
  induction hx with
  | @root S' T' hc hS hT =>
    intro p
    constructor
    · intro hp
      exact ⟨⟨p, hp, le_rfl⟩, broad_component_covered C _ _ _ _ hc hT p hp⟩
    · rintro ⟨_, u, hu, hpu⟩
      exact broad_component_closed C _ _ _ _ hc p (Finset.mem_univ p) u hu hpu
  | @stock S S' T T' hx hS hc hS' hT' ih =>
    intro p
    constructor
    · intro hp
      exact ⟨⟨p, hp, le_rfl⟩, broad_component_covered C _ _ _ _ hc hT' p hp⟩
    · rintro ⟨⟨q, hq, hqp⟩, u, hu, hpu⟩
      have hq0 := Finset.mem_erase.mp (hc.1 hq)
      have hu0 := Finset.mem_sdiff.mp (hc.2.1 hu)
      have hpS : p ∈ S := (ih p).mpr ⟨⟨q, hq0.2, hqp⟩, u, hu0.1, hpu⟩
      have hqmin : S.min' hS < q := lt_of_le_of_ne (Finset.min'_le S q hq0.2) hq0.1.symm
      have hpEr : p ∈ S.erase (S.min' hS) :=
        Finset.mem_erase.mpr ⟨ne_of_gt (lt_of_lt_of_le hqmin hqp), hpS⟩
      exact broad_component_closed C _ _ _ _ hc p hpEr u hu hpu
  | @skip S S' T T' hx hS hc hS' hT' ih =>
    intro p
    constructor
    · intro hp
      exact ⟨⟨p, hp, le_rfl⟩, broad_component_covered C _ _ _ _ hc hT' p hp⟩
    · rintro ⟨⟨q, hq, hqp⟩, u, hu, hpu⟩
      have hq0 := Finset.mem_erase.mp (hc.1 hq)
      have hu0 := hc.2.1 hu
      have hpS : p ∈ S := (ih p).mpr ⟨⟨q, hq0.2, hqp⟩, u, hu0, hpu⟩
      have hqmin : S.min' hS < q := lt_of_le_of_ne (Finset.min'_le S q hq0.2) hq0.1.symm
      have hpEr : p ∈ S.erase (S.min' hS) :=
        Finset.mem_erase.mpr ⟨ne_of_gt (lt_of_lt_of_le hqmin hqp), hpS⟩
      exact broad_component_closed C _ _ _ _ hc p hpEr u hu hpu
end ConsiderThenChoose

open ConsiderThenChoose

theorem solution {N K : ℕ} (C : Fin K → Finset (Fin N))
    (x : Finset (Fin N) × Finset (Fin K)) (hx : x ∈ stateSpace C) (p : Fin N) :
    p ∈ x.1 ↔ (∃ q ∈ x.1, q ≤ p) ∧ ∃ u ∈ x.2, p ∈ C u := by
  exact broad_state_invariant C x hx p

