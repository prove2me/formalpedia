-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppB.seed_count_cut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:15:17.028701+00:00
-- url     : https://prove2.me/submissions/13e82119-9293-4cec-9b09-6633a51e5f8c

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact Finset

theorem solution (G : Network) (hG : G.Valid) (X : Finset ℕ) (k : ℕ) (x q : ℕ → ℕ)
    (donor : ℕ → Fin 3 → ℕ) (P : Finset ℕ) (hP : P ⊆ range k)
    -- seeds of distinct copies are distinct, and so are the three donors of all copies
    (hx : Set.InjOn x (range k))
    (hdon : ∀ c c' t t', c < k → c' < k → donor c t = donor c' t' → c = c' ∧ t = t')
    -- P is the set of copies whose seed lies in X; their q lies outside X, and every donor of an
    -- absent copy lies outside X
    (hxX : ∀ c ∈ P, x c ∈ X) (hqX : ∀ c ∈ P, q c ∉ X)
    (hdX : ∀ c ∈ range k, c ∉ P → ∀ t, donor c t ∉ X)
    -- the base arc q → x of capacity two in every copy, and one unit from each donor of a copy
    -- to the seed of every other copy
    (hbase : ∀ c < k, (⟨q c, x c, 2⟩ : Arc) ∈ G.arcs)
    (hdarc : ∀ c < k, ∀ c' < k, c ≠ c' → ∀ t, (⟨donor c' t, x c, 1⟩ : Arc) ∈ G.arcs) :
    -- with j = |P| seeds present the cut is at least 2j + 3j(k - j) ...
    (((2 * P.card + 3 * P.card * (k - P.card) : ℕ) : ℝ) ≤ cut G X) ∧
    -- ... which exceeds L = 2k when 0 < j < k
    (0 < P.card → P.card < k → (2 * k : ℝ) < cut G X) := by
  classical
  set f : Arc → ℝ := fun e => if e.tail ∈ G.vertices \ X ∧ e.head ∈ X then e.capacity else 0
    with hf
  have fnn : ∀ a ∈ G.arcs, 0 ≤ f a := by
    intro a ha; simp only [f]; split_ifs
    · exact (hG a ha).2.2
    · exact le_refl 0
  have key : ∀ T : Finset Arc, (∀ a ∈ T, a ∈ G.arcs ∧ a.tail ∉ X ∧ a.head ∈ X) →
      ∑ a ∈ T, a.capacity ≤ cut G X := by
    intro T hT
    have h1 : ∑ a ∈ T, a.capacity = ∑ a ∈ T, f a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨ham, ht, hh⟩ := hT a ha
      have hc : a.tail ∈ G.vertices \ X ∧ a.head ∈ X := ⟨Finset.mem_sdiff.mpr ⟨(hG a ham).1, ht⟩, hh⟩
      simp only [f, if_pos hc]
    have h2 : ∑ a ∈ T, f a ≤ ∑ a ∈ G.arcs.toFinset, f a :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => List.mem_toFinset.mpr (hT a ha).1)
        (fun a ha _ => fnn a (List.mem_toFinset.mp ha))
    have h3 : ∑ a ∈ G.arcs.toFinset, f a ≤ (G.arcs.map f).sum := by
      rw [Finset.sum_eq_multiset_sum, List.toFinset_val, Multiset.map_coe, Multiset.sum_coe]
      exact ((List.dedup_sublist _).map f).sum_le_sum
        (fun y hy => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact fnn a ha)
    have : cut G X = (G.arcs.map f).sum := rfl
    linarith
  let T1 : Finset Arc := P.image fun c => (⟨q c, x c, 2⟩ : Arc)
  let T2 : Finset Arc := (P ×ˢ ((range k \ P) ×ˢ (univ : Finset (Fin 3)))).image
    fun p => (⟨donor p.2.1 p.2.2, x p.1, 1⟩ : Arc)
  have hPk : ∀ c ∈ P, c < k := fun c hc => mem_range.mp (hP hc)
  have hT : ∀ a ∈ T1 ∪ T2, a ∈ G.arcs ∧ a.tail ∉ X ∧ a.head ∈ X := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
      exact ⟨hbase c (hPk c hc), hqX c hc, hxX c hc⟩
    · obtain ⟨⟨c, c', t⟩, hp, rfl⟩ := mem_image.mp ha
      simp only [mem_product, mem_sdiff, mem_univ, and_true] at hp
      obtain ⟨hc, hc'k, hc'P⟩ := hp
      refine ⟨hdarc c (hPk c hc) c' (mem_range.mp hc'k) (fun h => hc'P (h ▸ hc)) t,
        hdX c' hc'k hc'P t, hxX c hc⟩
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨c, _, rfl⟩ := mem_image.mp ha1
    obtain ⟨p, _, hp⟩ := mem_image.mp ha2
    have := congrArg Arc.capacity hp
    simp at this
  have hs1 : ∑ a ∈ T1, a.capacity = 2 * P.card := by
    rw [sum_image]
    · simp [mul_comm]
    · intro c hc c' hc' h
      simp only [Arc.mk.injEq] at h
      exact hx (mem_range.mpr (hPk c hc)) (mem_range.mpr (hPk c' hc')) h.2.1
  have hs2 : ∑ a ∈ T2, a.capacity = ((P.card * ((k - P.card) * 3) : ℕ) : ℝ) := by
    rw [sum_image]
    · simp only [sum_const, card_product, card_sdiff_of_subset hP, card_range, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    · rintro ⟨c, c', t⟩ hp ⟨e, e', s⟩ hp' h
      simp only [Arc.mk.injEq] at h
      simp only [coe_product, Set.mem_prod, mem_coe, mem_sdiff, mem_range, mem_univ, and_true]
        at hp hp'
      obtain ⟨h1, h2⟩ := hdon c' e' t s hp.2.1 hp'.2.1 h.1
      have h3 := hx (mem_range.mpr (hPk c hp.1)) (mem_range.mpr (hPk e hp'.1)) h.2.1
      subst h1 h2 h3; rfl
  have hk := key (T1 ∪ T2) hT
  rw [sum_union hdisj, hs1, hs2] at hk
  have hcardle : P.card ≤ k := by simpa using card_le_card hP
  have hfirst : (((2 * P.card + 3 * P.card * (k - P.card) : ℕ) : ℝ) ≤ cut G X) := by
    have : ((2 * P.card + 3 * P.card * (k - P.card) : ℕ) : ℝ) =
        2 * (P.card : ℝ) + ((P.card * ((k - P.card) * 3) : ℕ) : ℝ) := by
      push_cast; ring
    linarith
  refine ⟨hfirst, ?_⟩
  intro h0 hlt
  have hnat : 2 * k < 2 * P.card + 3 * P.card * (k - P.card) := by
    obtain ⟨m, hm⟩ : ∃ m, k = P.card + m + 1 := ⟨k - P.card - 1, by omega⟩
    rw [hm, show P.card + m + 1 - P.card = m + 1 by omega]
    nlinarith
  have : ((2 * k : ℕ) : ℝ) < ((2 * P.card + 3 * P.card * (k - P.card) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h' := lt_of_lt_of_le this hfirst
  push_cast at h'
  exact h'
