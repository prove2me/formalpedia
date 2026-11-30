-- Prove2me | solution 1 for LefebvreVariations.ramsey_three_seven_ge_23
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T15:24:24.747961+00:00
-- url     : https://prove2.me/submissions/76b78efd-9e7f-454f-9ef5-5fde8fc6c747

import Definitions.hex_41.hex_e2.Def_Erdos77_asymmetric_ramsey

open Finset

namespace RamseyBits

/-! Ramsey's theorem with the bound `2 ^ (s + t)`, so the set in `asymmetricRamsey` is nonempty. -/

theorem ramsey_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ N s t, s + t ≤ N → ∀ A : Finset V, 2 ^ (s + t) ≤ #A →
      (∃ S ⊆ A, G.IsNClique s S) ∨ (∃ S ⊆ A, Gᶜ.IsNClique t S) := by
  classical
  intro N
  induction N with
  | zero =>
    intro s t h A _
    obtain rfl : s = 0 := by omega
    exact Or.inl ⟨∅, empty_subset _, SimpleGraph.isNClique_empty.mpr rfl⟩
  | succ N ih =>
    intro s t h A hA
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact Or.inl ⟨∅, empty_subset _, SimpleGraph.isNClique_empty.mpr rfl⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact Or.inr ⟨∅, empty_subset _, SimpleGraph.isNClique_empty.mpr rfl⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hpos : 0 < #A := lt_of_lt_of_le (Nat.two_pow_pos _) hA
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    set B := A.erase v
    have hB : #B + 1 = #A := card_erase_add_one hv
    have hsplit := card_filter_add_card_filter_not (s := B) (fun w => G.Adj v w)
    have h1 : 2 ^ (s' + 1 + (t' + 1)) = 2 ^ (s' + (t' + 1)) + 2 ^ (s' + 1 + t') := by
      rw [show s' + 1 + (t' + 1) = (s' + (t' + 1)) + 1 by omega,
        show s' + 1 + t' = s' + (t' + 1) by omega, pow_succ]; ring
    by_cases hN : 2 ^ (s' + (t' + 1)) ≤ #(B.filter (fun w => G.Adj v w))
    · rcases ih s' (t' + 1) (by omega) _ hN with ⟨S, hS, hc⟩ | ⟨S, hS, hc⟩
      · refine Or.inl ⟨insert v S, ?_, hc.insert fun b hb => (mem_filter.mp (hS hb)).2⟩
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hv
        · exact mem_of_mem_erase (mem_filter.mp (hS hx)).1
      · exact Or.inr ⟨S, fun x hx => mem_of_mem_erase (mem_filter.mp (hS hx)).1, hc⟩
    · have hM : 2 ^ (s' + 1 + t') ≤ #(B.filter (fun w => ¬ G.Adj v w)) := by omega
      rcases ih (s' + 1) t' (by omega) _ hM with ⟨S, hS, hc⟩ | ⟨S, hS, hc⟩
      · exact Or.inl ⟨S, fun x hx => mem_of_mem_erase (mem_filter.mp (hS hx)).1, hc⟩
      · refine Or.inr ⟨insert v S, ?_, hc.insert fun b hb => ?_⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact hv
          · exact mem_of_mem_erase (mem_filter.mp (hS hx)).1
        · have hb' := mem_filter.mp (hS hb)
          exact (SimpleGraph.compl_adj G v b).mpr ⟨(ne_of_mem_erase hb'.1).symm, hb'.2⟩

theorem ramsey_mem (k l : ℕ) : 2 ^ (k + l) ∈ {n : Nat | ∀ G : SimpleGraph (Fin n),
    (∃ s : Finset (Fin n), G.IsNClique k s) ∨ (∃ s : Finset (Fin n), Gᶜ.IsNClique l s)} := by
  intro G
  rcases ramsey_aux G _ k l le_rfl univ (by simp) with ⟨S, -, h⟩ | ⟨S, -, h⟩
  · exact Or.inl ⟨S, h⟩
  · exact Or.inr ⟨S, h⟩

/-! A Boolean check that no `k`-subset of `l` is pairwise related by `A`. -/

def noSet (A : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, _ => false
  | k + 1, l => l.all fun v => noSet A k (l.filter fun w => v < w && A v w)

theorem noSet_spec (A : ℕ → ℕ → Bool) (k : ℕ) : ∀ (l : List ℕ) (s : Finset ℕ),
    noSet A k l = true → #s = k → (∀ x ∈ s, x ∈ l) →
      (∀ x ∈ s, ∀ y ∈ s, x < y → A x y = true) → False := by
  induction k with
  | zero => intro l s h; simp [noSet] at h
  | succ k ih =>
    intro l s h hs hl hA
    have hne : s.Nonempty := card_pos.mp (by omega)
    set v := s.min' hne
    have hv : v ∈ s := min'_mem s hne
    have h' := List.all_eq_true.mp h v (hl v hv)
    refine ih _ (s.erase v) h' (by rw [card_erase_of_mem hv, hs]; rfl) ?_ ?_
    · intro x hx
      have hxs := mem_of_mem_erase hx
      have hvx : v < x := lt_of_le_of_ne (min'_le s x hxs) (ne_of_mem_erase hx).symm
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hl x hxs, hvx, hA v hv x hxs hvx⟩
    · intro x hx y hy hxy
      exact hA x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy

/-- A graph on `Fin m` has no `k`-clique if `noSet A k l` holds, where `A` holds on every
adjacent pair `a < b` and `l` contains every vertex. -/
theorem no_clique {m : ℕ} (R : SimpleGraph (Fin m)) (A : ℕ → ℕ → Bool) (k : ℕ) (l : List ℕ)
    (hR : ∀ a b : Fin m, a.val < b.val → R.Adj a b → A a.val b.val = true)
    (hl : ∀ a : Fin m, a.val ∈ l) (h : noSet A k l = true) (s : Finset (Fin m))
    (hs : R.IsNClique k s) : False := by
  refine noSet_spec A k l (s.map Fin.valEmbedding) h (by rw [card_map, hs.card_eq]) ?_ ?_
  · intro x hx
    obtain ⟨a, -, rfl⟩ := mem_map.mp hx
    exact hl a
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hR a b hxy (hs.isClique ha hb (Fin.ne_of_val_ne (Nat.ne_of_lt hxy)))

/-- The graph on `Fin m` whose adjacency rows are the bitmasks `rows`. -/
def adjB (rows : List ℕ) (a b : ℕ) : Bool := (rows.getD a 0).testBit b || (rows.getD b 0).testBit a

def graph (rows : List ℕ) (m : ℕ) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel fun a b => adjB rows a.val b.val = true

theorem lower_bound (rows : List ℕ) (n k l : ℕ)
    (h1 : noSet (adjB rows) k (List.range n) = true)
    (h2 : noSet (fun a b => !adjB rows a b) l (List.range n) = true) :
    n + 1 ≤ Erdos77.asymmetricRamsey k l := by
  unfold Erdos77.asymmetricRamsey
  refine le_csInf ⟨_, ramsey_mem k l⟩ fun m hm => ?_
  by_contra hlt
  have hmn : m ≤ n := by omega
  have hl : ∀ a : Fin m, a.val ∈ List.range n := fun a => List.mem_range.mpr (by omega)
  rcases hm (graph rows m) with ⟨s, hs⟩ | ⟨s, hs⟩
  · refine no_clique _ (adjB rows) k _ (fun a b _ hab => ?_) hl h1 s hs
    rcases (SimpleGraph.fromRel_adj _ a b).mp hab with ⟨-, h | h⟩
    · exact h
    · simpa [adjB, Bool.or_comm] using h
  · refine no_clique _ _ l _ (fun a b _ hab => ?_) hl h2 s hs
    rw [SimpleGraph.compl_adj] at hab
    simp only [graph, SimpleGraph.fromRel_adj, not_and, not_or] at hab
    simpa using (hab.2 hab.1).1

end RamseyBits

/-- Adjacency rows of a triangle-free graph on 22 vertices with no independent 7-set:
bit b of entry a is set when a ~ b. -/
def rows22 : List ℕ := [1317890, 737537, 600584, 1459204, 387072, 2644224, 331136, 1728576, 1089634, 2408452, 2129993, 131189, 237601, 2101652, 698, 530192, 1052758, 2103434, 524889, 295078, 2163081, 1189408]

lemma check_clique : RamseyBits.noSet (RamseyBits.adjB rows22) 3 (List.range 22) = true := by
  decide +kernel

lemma check_indep :
    RamseyBits.noSet (fun a b => !RamseyBits.adjB rows22 a b) 7 (List.range 22) = true := by
  decide +kernel

theorem solution : 23 ≤ Erdos77.asymmetricRamsey 3 7 :=
  RamseyBits.lower_bound rows22 22 3 7 check_clique check_indep
