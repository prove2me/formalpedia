-- Prove2me | solution 1 for LefebvreVariations.triangle_ramsey_three_colours_ge_17
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T15:47:56.632543+00:00
-- url     : https://prove2.me/submissions/eda09754-8c6c-4683-94a0-ea263ba6ebf3

import Definitions.hex_c9.hex_c4.Def_erdos183_core

open Finset

namespace Ramsey3Col

/-! Ramsey's theorem with the bound `2 ^ (s + t)`. -/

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

/-! Every `3`-colouring of `K_(2^67)` has a monochromatic triangle. -/

theorem forces : Erdos183.ForcesMonochromaticTriangle (2 ^ 67) 3 := by
  classical
  intro C hC
  have h0 := ramsey_aux (C.labelGraph 0) _ 3 64 le_rfl univ (by simp)
  rcases h0 with ⟨S, -, hS⟩ | ⟨S, -, hS⟩
  · exact hC 0 S hS
  have h1 := ramsey_aux (C.labelGraph 1) _ 3 3 le_rfl S (by rw [hS.card_eq]; norm_num)
  rcases h1 with ⟨T, -, hT⟩ | ⟨T, hTS, hT⟩
  · exact hC 1 T hT
  refine hC 2 T ⟨fun x hx y hy hxy => ?_, hT.card_eq⟩
  have a0 := hS.isClique (hTS hx) (hTS hy) hxy
  have a1 := hT.isClique hx hy hxy
  simp only [SimpleGraph.compl_adj, SimpleGraph.TopEdgeLabeling.labelGraph_adj, not_exists] at a0 a1
  simp only [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
  refine ⟨hxy, ?_⟩
  have := a0.2 hxy
  have := a1.2 hxy
  omega

end Ramsey3Col

/-- Cubic class of each element of `GF(16) = 𝔽₂[x]/(x⁴+x+1)`, as a bitmask `0..15`:
`log a mod 3` for `a ≠ 0`. -/
def cls : List ℕ := [0, 0, 1, 1, 2, 2, 2, 1, 0, 2, 0, 1, 0, 1, 2, 0]

/-- Colour of `{a, b}`: the cubic class of `a - b = a xor b`. -/
def col (a b : ℕ) : Fin 3 := ⟨cls.getD (a ^^^ b) 0 % 3, Nat.mod_lt _ (by norm_num)⟩

def gg (m : ℕ) : SimpleGraph.TopEdgeLabeling (Fin m) (Fin 3) :=
  SimpleGraph.EdgeLabeling.mk (fun x y _ => col x.val y.val) (by
    intro x y _
    simp only [col, Nat.xor_comm])

def colB (c : ℕ) (a b : ℕ) : Bool := a != b && (col a b).val == c

lemma check : ∀ c < 3, Ramsey3Col.noSet (colB c) 3 (List.range 16) = true := by
  decide +kernel

theorem gg_triangleFree (m : ℕ) (hm : m ≤ 16) : Erdos183.TriangleFree (gg m) := by
  intro c s hs
  refine Ramsey3Col.no_clique _ (colB c.val) 3 (List.range 16) (fun a b _ hab => ?_)
    (fun a => List.mem_range.mpr (by omega)) (check c.val c.isLt) s hs
  obtain ⟨H, hH⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj a b).mp hab
  have hH' : col a.val b.val = c := hH
  simp [colB, hH', Fin.val_ne_of_ne H]

theorem solution : 17 ≤ Erdos183.triangleRamseyNumber 3 := by
  unfold Erdos183.triangleRamseyNumber
  refine le_csInf ⟨_, Ramsey3Col.forces⟩ fun m hm => ?_
  by_contra hlt
  exact hm (gg m) (gg_triangleFree m (by omega))
