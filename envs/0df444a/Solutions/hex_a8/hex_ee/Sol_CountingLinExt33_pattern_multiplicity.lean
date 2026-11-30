-- Prove2me | solution 1 for CountingLinExt33.pattern_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T07:08:12.758726+00:00
-- url     : https://prove2.me/submissions/305b51d9-31ed-4bce-9e0f-f3624d393b28

import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main
open CountingLinExt33

private theorem rank_order {α : Type} [PartialOrder α] [Fintype α] {k : ℕ}
    (hk : Fintype.card α = k) : ∃ rank : α ≃ Fin k,
    ∀ x y, x ≤ y → rank x ≤ rank y := by
  classical
  let : Fintype (LinearExtension α) := inferInstanceAs (Fintype α)
  let e := (Fintype.orderIsoFinOfCardEq (LinearExtension α) hk).symm
  let idEquiv : α ≃ LinearExtension α := Equiv.refl α
  let f := @toLinearExtension α ‹PartialOrder α›
  exact ⟨idEquiv.trans e.toEquiv, fun x y hxy => e.monotone (f.monotone' hxy)⟩

private theorem rank_relation {n : ℕ} (r : Fin n → Fin n → Prop)
    (h : ∀ x, ¬ Relation.TransGen r x x) :
    ∃ rank : Fin n ≃ Fin n, ∀ x y, r x y → rank x < rank y := by
  let Q := reachOrder r h
  obtain ⟨rank, hrank⟩ := @rank_order (Fin n) Q _ n (by simp)
  refine ⟨rank, fun x y hxy => Nat.lt_of_le_of_ne (hrank x y ?_) ?_⟩
  · exact Or.inr (Relation.TransGen.single hxy)
  · intro he
    exact h x (Relation.TransGen.single (rank.injective (Fin.ext he) ▸ hxy))

private theorem sum_weights {n : ℕ} (B : Finset (Fin n)) (g : Fin n → Option (Fin n))
    (weight : Option (Fin n) → ℕ) :
    (∑ v ∈ B, weight (g v)) = ∑ y : Option (Fin n), patternMult B g y * weight y := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' (s := B) (t := Finset.univ)
    (g := g) (fun _ _ => Finset.mem_univ _) weight]
  simp [patternMult, Finset.sum_const]

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (_hB : Antichain P B) (g g' : Fin n → Option (Fin n))
    (hg : Compatible P B g) (hg' : Compatible P B g')
    (hM : ∀ y ∈ upperCore P B, patternMult B g (some y) = patternMult B g' (some y)) :
    g = g' := by
  classical
  obtain ⟨rank, hrank⟩ := rank_relation (augmented P B g) hg.2
  let weight (x : Option (Fin n)) : ℕ := x.elim 0 (fun y => (rank y).val)
  have hcount (f : Fin n → Option (Fin n)) (hf : Compatible P B f)
      (y : Fin n) (hy : y ∉ upperCore P B) : patternMult B f (some y) = 0 := by
    unfold patternMult
    apply Finset.card_eq_zero.2
    apply Finset.eq_empty_iff_forall_notMem.2
    intro v hv
    obtain ⟨hvB, hfv⟩ := Finset.mem_filter.1 hv
    by_cases hs : (successors P B v).Nonempty
    · obtain ⟨z, hz, hfz⟩ := (hf.1 v).1 ⟨hvB, hs⟩
      have he : z = y := Option.some.inj (hfz.symm.trans hfv)
      exact hy (Finset.mem_biUnion.2 ⟨v, hvB, he ▸ hz⟩)
    · rw [(hf.1 v).2 (Or.inr hs)] at hfv
      cases hfv
  have hsum : (∑ v ∈ B, weight (g v)) = ∑ v ∈ B, weight (g' v) := by
    rw [sum_weights, sum_weights]
    apply Finset.sum_congr rfl
    intro y _
    cases y with
    | none => simp [weight]
    | some y =>
      by_cases hy : y ∈ upperCore P B
      · rw [hM y hy]
      · rw [hcount g hg y hy, hcount g' hg' y hy]
  have coordinate (v : Fin n) (hv : v ∈ B) :
      weight (g v) ≤ weight (g' v) ∧
      (weight (g v) = weight (g' v) → g v = g' v) := by
    by_cases hs : (successors P B v).Nonempty
    · obtain ⟨y, _, hy⟩ := (hg.1 v).1 ⟨hv, hs⟩
      obtain ⟨z, hz, hgz⟩ := (hg'.1 v).1 ⟨hv, hs⟩
      rw [hy, hgz]
      by_cases he : y = z
      · simp [he]
      · have hlt : (rank y).val < (rank z).val := hrank y z (Or.inr ⟨v, hv, hy, hz, he⟩)
        exact ⟨hlt.le, fun h => (Nat.ne_of_lt hlt h).elim⟩
    · rw [(hg.1 v).2 (Or.inr hs), (hg'.1 v).2 (Or.inr hs)]
      simp
  funext v
  by_cases hv : v ∈ B
  · apply (coordinate v hv).2
    apply Nat.le_antisymm (coordinate v hv).1
    by_contra! h
    exact (ne_of_lt (Finset.sum_lt_sum (fun u hu => (coordinate u hu).1) ⟨v, hv, h⟩)) hsum
  · rw [(hg.1 v).2 (Or.inl hv), (hg'.1 v).2 (Or.inl hv)]
