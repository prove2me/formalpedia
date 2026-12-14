-- Prove2me | solution 1 for WeakStrongMSR.lemma_3_29
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:11.060767+00:00
-- url     : https://prove2.me/submissions/f6a67283-c598-44b3-a4a6-edc9b5a71525

import Mathlib
import Definitions.hex_20.hex_92.Def_MinSumClust_IsMetric
import Definitions.hex_89.hex_f7.Def_MinSumRadiiPTAS_Main_Basic
import Definitions.hex_45.hex_14.Def_WeakStrongMSR_Model
import Definitions.hex_76.hex_c0.Def_WeakStrongMSR_Estimates

open scoped Classical
open WeakStrongMSR

set_option autoImplicit false

private theorem lowerMedian_bounds {m g : Multiset ℝ} {a b : ℝ}
    (hsub : g ≤ m) (hmajor : m.card < 2 * g.card)
    (hb : ∀ z ∈ g, a ≤ z ∧ z ≤ b) :
    a ≤ lowerMedian m ∧ lowerMedian m ≤ b := by
  let l := m.sort (· ≤ ·)
  let k := (m.card - 1) / 2
  have hlen : l.length = m.card := Multiset.length_sort (· ≤ ·)
  have hs : l.SortedLE := (Multiset.pairwise_sort m (· ≤ ·)).sortedLE
  have hk : k < l.length := by
    have := Multiset.card_le_card hsub
    omega
  -- Both the prefix and the suffix through the median contain a good value.
  have hits (t : List ℝ) (ht : t.Sublist l) (hc : m.card ≤ 2 * t.length) :
      ∃ z ∈ t, z ∈ g := by
    by_contra h
    have hd : Disjoint (t : Multiset ℝ) g :=
      Multiset.disjoint_left.mpr fun {z} hz hg => h ⟨z, hz, hg⟩
    have ht' : (t : Multiset ℝ) ≤ m :=
      (Multiset.coe_le.mpr ht.subperm).trans_eq (Multiset.sort_eq m (· ≤ ·))
    have hcard := Multiset.card_le_card (Multiset.union_le ht' hsub)
    rw [← Multiset.add_eq_union_iff_disjoint.mpr hd, Multiset.card_add, Multiset.coe_card] at hcard
    omega
  change a ≤ l.getD k 0 ∧ l.getD k 0 ≤ b
  rw [List.getD_eq_getElem _ _ hk]
  constructor
  · obtain ⟨z, hz, hg⟩ := hits (l.take (k + 1)) (List.take_sublist _ _) (by
      rw [List.length_take]
      omega)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [List.getElem_take] at hg
    refine (hb _ hg).1.trans (hs.getElem_le_getElem_of_le ?_)
    rw [List.length_take] at hi
    omega
  · obtain ⟨z, hz, hg⟩ := hits (l.drop k) (List.drop_sublist _ _) (by
      rw [List.length_drop]
      omega)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [List.getElem_drop] at hg
    exact (hs.getElem_le_getElem_of_le (Nat.le_add_right k i)).trans (hb _ hg).2

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsMetric d)
    (C : Finset (Sym2 (Fin n))) (adv : Adversary n) (cJ : Fin n) (RJ : ℝ)
    (B' W : Finset (Fin n)) (hB' : ∀ y ∈ B', d cJ y ≤ RJ) (x : Fin n)
    (hgood : W.card < 2 * (W.filter (fun v => v ∈ B' ∧ s(x, v) ∉ C)).card) :
    (d cJ x ≤ mdComp d (weakDist d C adv) cJ W x ∧
      mdComp d (weakDist d C adv) cJ W x ≤ d cJ x + 2 * RJ) ∧
    (x ∈ B' → mdComp d (weakDist d C adv) cJ W x ≤ 3 * RJ) ∧
    (mdComp d (weakDist d C adv) cJ W x ≤ 3 * RJ → d cJ x ≤ 3 * RJ) := by
  let G := W.filter (fun v => v ∈ B' ∧ s(x, v) ∉ C)
  let f := fun v => weakDist d C adv x v + d cJ v
  have hG : G ⊆ W := Finset.filter_subset _ _
  have bounds : d cJ x ≤ mdComp d (weakDist d C adv) cJ W x ∧
      mdComp d (weakDist d C adv) cJ W x ≤ d cJ x + 2 * RJ := by
    refine lowerMedian_bounds (m := W.val.map f) (g := G.val.map f)
      (Multiset.map_le_map (Finset.val_le_iff.mpr hG)) ?_ ?_
    · rw [Multiset.card_map, Multiset.card_map]
      exact hgood
    · intro z hz
      obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨_, hvB, hvC⟩ := Finset.mem_filter.mp (show v ∈ G from hv)
      obtain ⟨⟨hdiag, _, hsymm, htri⟩, _⟩ := hd
      have honest : weakDist d C adv x v = d x v := by
        by_cases hxv : x = v
        · subst v
          simp [weakDist, hdiag]
        · simp [weakDist, hxv, hvC]
      dsimp only [f]
      rw [honest]
      constructor
      · linarith only [htri cJ v x, hsymm v x]
      · linarith only [htri x cJ v, hsymm x cJ, hB' v hvB]
  refine ⟨bounds, ?_, fun h => bounds.1.trans h⟩
  intro hx
  linarith only [bounds.2, hB' x hx]
